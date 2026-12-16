import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.PrimeCharPCondition2
import P.AbcPolynomialMethod.WittCoordinatePolynomials.PolynomialMapAlgHom
import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.AlgebraMapLeMul
import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.CenterInvariant2
import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction
import P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInrDep
import P.AbcPolynomialMethod.WittCoordinatePolynomials.WittVectorCondition2
section

namespace ExplicitBounds.SubspaceTheorem
open MvPolynomial WittVectorDegrees WittVectorDegrees.EmbDomainInjectiveTsumSumTheory in
private theorem existsElimArithmeticAction {n q c m l : ℕ} (h : MulLtMulRightRpowPosTheory.WittVectorCondition_10 n (q + 1) c m
    l) (p
    : ℕ) [Fact p.Prime]
    (T : ℕ) (hT : (m + 1) * (m + 2) * p ^ m ≤ T) (k : Type) [Field k] [CharP k p]
    (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)) :
    ∃ P, elimInProof_2 B' m (l * T) ((l + c) * T) T P ∧
      ∀ b i, SupportFinsuppCondition (wittVector_8 p i) (l * T) (WittVectorDegrees.ev k (arithmeticActionImpl (B' b) (WittVectorDegrees.aevalIdentity p k)) P) := by
  classical
  obtain ⟨x, hx0, hx1, hx⟩ := h p (Fact.out : p.Prime).pos T hT
  obtain ⟨u, hu0, hu⟩ := actionEqY (A := WittVectorDegrees.ProjectiveVarietiesCondition n m) (C := Option (Fin q) × IsCMCondition_2 p n m l c T)
    (k := k) (fun a => a.wt (wittVector_10 p)) (fun cc => subMembership p n m l c T cc.2) hx0 hx1
    (by rw [isCMConditionEqSum]; simpa [eNNRealLeMetric] using hx)
    (fun cc a' => algebraMapLeMul p n m l c T (cc.1.elim 1 B') cc.2 a')
    (fun cc a' h => subMembershipBound_2 _ cc.2 a' h)
  have hnone : ∀ cc, (u.sum fun a t => t * algebraMapLeMul p n m l c T (1 : Matrix (Fin n) (Fin n)
      (WittVector p k)) cc a) = 0 := fun cc => hu (none, cc)
  have hsome : ∀ b cc, (u.sum fun a t => t * algebraMapLeMul p n m l c T (B' b) cc a) = 0 :=
    fun b cc => hu (some b, cc)
  refine ⟨starRingEndEqPadicAlgCl u, ⟨valueNeZero_61 hu0, supportedMembership_4 u, ?_, fun b i => polynomialConditionArithmetic (hsome b) i,
    fun b e i0 i => arithmeticActionChart (B' b) e i0 i (insertGtMul (hsome b) i),
    fun b e i0 => polynomialConditionArithmetic_2 (hsome b) e i0⟩, fun b i => insertGtMul (hsome b) i⟩
  intro d hd
  obtain ⟨a, rfl⟩ := supIdentityEqD (supportedMembership_4 u) hd
  have hupImpl : ∀ i, a.wt (wittVector_8 p i) ≤ (l + c) * T := fun i => by
    have := polynomialConditionArithmetic hnone i (supIdentity a) (by rwa [arithmeticActionEqEval, depEqQ])
    rwa [finsuppIdentity_24] at this
  rw [finsuppIdentity_24, depEqSum]
  calc ∑ i, a.wt (wittVector_8 p i) ≤ ∑ _i : Fin n, (l + c) * T := Finset.sum_le_sum fun i _ => hupImpl i
    _ = n * ((l + c) * T) := by simp

end ExplicitBounds.SubspaceTheorem

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section Grading
variable {σ τ K : Type} [CommRing K] {M : Type} [AddCommMonoid M]

private theorem polynomialAeval {w : σ → M} {w' : τ → M} {g : σ → MvPolynomial τ K}
    (hg : ∀ v, (g v).IsWeightedHomogeneous w' (w v)) {R : MvPolynomial σ K} {n : M}
    (hR : R.IsWeightedHomogeneous w n) : (aeval g R).IsWeightedHomogeneous w' n := by
  classical
  rw [R.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun a ha => ?_
  rw [aeval_monomial, algebraMap_eq, ← hR (mem_support_iff.1 ha), Finsupp.weight_apply, Finsupp.sum]
  refine IsWeightedHomogeneous.C_mul ?_ _
  rw [Finsupp.prod]
  exact IsWeightedHomogeneous.prod _ _ _ fun v _ => (hg v).pow _

private theorem aevalEqWeightedHomogeneous {w : σ → M} {w' : τ → M} {g : σ → MvPolynomial
    τ K}
    (hg : ∀ v, (g v).IsWeightedHomogeneous w' (w v)) (n : M) (R : MvPolynomial σ K) :
    aeval g (weightedHomogeneousComponent w n R) = weightedHomogeneousComponent w' n (aeval g
        R) := by
  classical
  refine MvPolynomial.induction_on' R (fun a c => ?_) (fun R S hR hS => ?_)
  · have h₁ := isWeightedHomogeneous_monomial w a c (rfl : Finsupp.weight w a = _)
    have h₂ := polynomialAeval hg h₁
    rw [weightedHomogeneousComponent_of_mem h₁, weightedHomogeneousComponent_of_mem h₂]
    split_ifs <;> simp
  · simp only [map_add, hR, hS]

private theorem weightedHomogeneousComponentSubset (w : σ → M) (n : M) (R : MvPolynomial
    σ K) :
    (weightedHomogeneousComponent w n R).support ⊆ R.support := by
  classical
  rw [support_weightedHomogeneousComponent]
  exact Finset.filter_subset _ _

variable (K) in
private def mvPolynomialInProof_400 (w : σ → ℤ) : WittVectorDegrees.MulCompatibleAddSubgroups (MvPolynomial σ K) where
  F z := (weightedHomogeneousSubmodule K w z).toAddSubgroup
  one := isWeightedHomogeneous_one K w
  mul ha hb := IsWeightedHomogeneous.mul ha hb

private theorem mvPolynomialIffIsWeighted {w : σ → ℤ} {z : ℤ} {R : MvPolynomial σ K} :
    R ∈ (mvPolynomialInProof_400 K w).F z ↔ R.IsWeightedHomogeneous w z := Iff.rfl
end Grading

section Frames
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private def elimInrDep_3 (p : ℕ) {ι : Type} {dep : ι → ℕ} : elimInr dep → ℤ := fun v => (p : ℤ) ^ v.1.2

private def elimInrDep_12 (p : ℕ) {N : ℕ} {dep : Fin (N + 1) → ℕ} : elimInr dep → ℤ :=
  fun v => if v.1.1 = 0 then 0 else (p : ℤ) ^ v.1.2

private theorem arithmeticActionIdentity_76 (m N : ℕ) (subringMvPolynomial_2 : Matrix (Fin N) (Fin N) (WittVector p K)) :
    wittVectorAevalIdentity p K m N subringMvPolynomial_2 = WittVectorDegrees.arithmeticActionImpl subringMvPolynomial_2 (aevalIdentity p (fun _ : Fin N => m + 1) K) := by
  funext i
  simp only [wittVectorAevalIdentity, WittVectorDegrees.arithmeticActionImpl, Matrix.mulVec, dotProduct, Matrix.map_apply, WittVectorDegrees.coeffEqSupport, algebraMap_eq]

omit [Fact (Nat.Prime p)] in
private theorem mvPolynomialDep_2 (m N : ℕ) (l : Fin N) :
    WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_400 K (elimInrDep_3 p (dep := fun _ : Fin N => m + 1))) 1 m (aevalIdentity p (fun _ : Fin N => m
        + 1) K l) := by
  intro j hj
  simp only [aevalIdentity, WittVector.coeff_mk, dif_pos (Nat.lt_succ_of_le hj), mvPolynomialIffIsWeighted, one_mul]
  exact isWeightedHomogeneous_X K _ _

private theorem coeffIsWeightedHomogeneous (m N : ℕ) (subringMvPolynomial_2 : Matrix (Fin N) (Fin N) (WittVector p
    K))
    (v : elimInr fun _ : Fin N => m + 1) :
    ((wittVectorAevalIdentity p K m N subringMvPolynomial_2 v.1.1).coeff v.1.2).IsWeightedHomogeneous (elimInrDep_3 p) (elimInrDep_3 p v) := by
  have h := WittVectorDegrees.AnalyticAtCondition.arithmeticActionImpl (Φ := mvPolynomialInProof_400 K (elimInrDep_3 p)) (k := K) (fun c => isWeightedHomogeneous_C _
      c) subringMvPolynomial_2
    (fun l => mvPolynomialDep_2 m N l) v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
  rw [mvPolynomialIffIsWeighted, one_mul] at h
  rw [arithmeticActionIdentity_76]
  exact h

omit [Fact (Nat.Prime p)] in
private theorem mvPolynomialDep_4 (m N : ℕ) :
    WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_400 K (elimInrDep_12 p (dep := fun _ : Fin (N + 1) => m + 1))) 0 m
      (aevalIdentity p (fun _ : Fin (N + 1) => m + 1) K 0) := by
  intro j hj
  simp only [aevalIdentity, WittVector.coeff_mk, dif_pos (Nat.lt_succ_of_le hj), mvPolynomialIffIsWeighted, zero_mul]
  have h := isWeightedHomogeneous_X K (elimInrDep_12 p (dep := fun _ : Fin (N + 1) => m + 1))
    ⟨(0, j), Nat.lt_succ_of_le hj⟩
  simpa [elimInrDep_12] using h

omit [Fact (Nat.Prime p)] in
private theorem mvPolynomialDep_5 (m N : ℕ) (i : Fin N) :
    WittVectorDegrees.AnalyticAtCondition (mvPolynomialInProof_400 K (elimInrDep_12 p (dep := fun _ : Fin (N + 1) => m + 1))) 1 m
      (aevalIdentity p (fun _ : Fin (N + 1) => m + 1) K i.succ) := by
  intro j hj
  simp only [aevalIdentity, WittVector.coeff_mk, dif_pos (Nat.lt_succ_of_le hj), mvPolynomialIffIsWeighted, one_mul]
  have h := isWeightedHomogeneous_X K (elimInrDep_12 p (dep := fun _ : Fin (N + 1) => m + 1))
    ⟨(i.succ, j), Nat.lt_succ_of_le hj⟩
  simpa [elimInrDep_12, Fin.succ_ne_zero] using h

private theorem coeffIsWeightedHomogeneous_2 (m N : ℕ) (e : Fin N → ℕ) (v : elimInr fun _ : Fin N =>
    m + 1) :
    ((aevalIdentitySucc p K m N e v.1.1).coeff v.1.2).IsWeightedHomogeneous (elimInrDep_12 p) (elimInrDep_3 p v) := by
  have h := ((mvPolynomialDep_4 (K := K) (p := p) m N).pow (e v.1.1)).mul (mvPolynomialDep_5 m N v.1.1)
    v.1.2 (Nat.le_of_lt_succ v.2)
  rw [mvPolynomialIffIsWeighted, mul_zero, zero_add, one_mul] at h
  exact h

private theorem weightedHomogeneousComponentInProof_5 (m N : ℕ) (subringMvPolynomial_2 : Matrix (Fin N) (Fin N) (WittVector p K)) (n :
    ℤ)
    (R : idealMvPowerSeries K fun _ : Fin N => m + 1) :
    ev K _ (wittVectorAevalIdentity p K m N subringMvPolynomial_2) (weightedHomogeneousComponent (elimInrDep_3 p) n R) =
      weightedHomogeneousComponent (elimInrDep_3 p) n (ev K _ (wittVectorAevalIdentity p K m N subringMvPolynomial_2) R) :=
  aevalEqWeightedHomogeneous (coeffIsWeightedHomogeneous m N subringMvPolynomial_2) n R

private theorem weightedHomogeneousComponentInProof_3 (m N : ℕ) (e : Fin N → ℕ) (n : ℤ) (R : idealMvPowerSeries K fun _ : Fin N => m
    + 1) :
    ev K _ (aevalIdentitySucc p K m N e) (weightedHomogeneousComponent (elimInrDep_3 p) n R) =
      weightedHomogeneousComponent (elimInrDep_12 p) n (ev K _ (aevalIdentitySucc p K m N e) R) :=
  aevalEqWeightedHomogeneous (coeffIsWeightedHomogeneous_2 m N e) n R
end Frames

section Points
open scoped Polynomial
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m N : ℕ}

private theorem arithmeticActionIdentity_118 {S : Type} [CommRing S] [Algebra K S] (φ : (idealMvPowerSeries K fun _ : Fin N => m
    + 1) →ₐ[K] S)
    (z : Fin N → WittVector p S) (hz : ∀ i j (hj : j < m + 1), φ (X ⟨(i, j), hj⟩) = (z i).coeff j)
    (subringMvPolynomial_2 : Matrix (Fin N) (Fin N) (WittVector p K)) (Q : idealMvPowerSeries K fun _ : Fin N => m + 1) :
    φ (ev K _ (wittVectorAevalIdentity p K m N subringMvPolynomial_2) Q) =
      WittVectorDegrees.ev K (WittVectorDegrees.arithmeticActionImpl subringMvPolynomial_2 z) (rename (fun v : elimInr (fun _ : Fin N => m + 1) => v.1) Q) := by
  rw [subfieldIdentity, XNeZeroWeightTheory.mvPolynomialIdentity_32]
  refine DFunLike.congr_fun (evalIdentity_5 fun l => ?_) Q
  rw [arithmeticActionIdentity_76]
  change WittVector.truncate (m + 1) (WittVector.map (φ : (idealMvPowerSeries K fun _ : Fin N => m + 1) →+* S)
    (WittVectorDegrees.arithmeticActionImpl subringMvPolynomial_2 (aevalIdentity p (fun _ : Fin N => m + 1) K) l)) = _
  rw [WittVectorDegrees.wittVectorEqArithmeticAction φ subringMvPolynomial_2 (aevalIdentity p (fun _ : Fin N => m + 1) K) l]
  refine WittVectorDegrees.wittVectorIdentity_7 subringMvPolynomial_2 (fun i => DepWittVectorTheory.wittVectorIffCoeff.2 fun j hj => ?_) l
  rw [WittVector.map_coeff]
  simp only [aevalIdentity, WittVector.coeff_mk, dif_pos hj, AlgHom.coe_toRingHom]
  exact hz i j hj

private theorem polynomialDvdArithmeticAction_3 [CharP K p] {k : Type} [Field k] [Algebra K k] {q μ₁ μ₂ T : ℕ}
    {B' : Fin q → Matrix (Fin N) (Fin N) (WittVector p K)} {P : MvPolynomial (WittVectorDegrees.V N) K}
    (hP : WittVectorDegrees.elimInProof_2 B' m μ₁ μ₂ T P) (b : Fin q) {e : Fin N → ℕ} {i0 : Fin N} (he : ¬ p ∣ e i0)
    {u : WittVector p k[X]} {y : Fin N → WittVector p k[X]} (hu : u.coeff 0 = Polynomial.X)
    (hy : ∀ i, ((y i).coeff 0).eval 0 ≠ 0) :
    Polynomial.X ^ (μ₁ * ∑ i, e i - (μ₂ + 2 * T * ∑ i, e i)) ∣
      WittVectorDegrees.ev K (WittVectorDegrees.arithmeticActionImpl (B' b) fun i => u ^ e i * y i) P := by
  by_cases hM : μ₂ + 2 * T * ∑ i, e i ≤ μ₁ * ∑ i, e i
  swap
  · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero]; exact one_dvd _
  obtain ⟨Φ, hΦ, aevalEqEvalEval, hunit, hdvd⟩ := WittVectorDegrees.algebraMapMemPolynomial (0 : k)
  simp only [map_zero, sub_zero] at hΦ hdvd
  apply hdvd
  have : CharP (RatFunc k) p := charP_of_injective_algebraMap (algebraMap K (RatFunc k)).injective p
  have hk : ∀ x : K, algebraMap K (RatFunc k) x ∈ Φ.F 0 := fun x => by
    rw [IsScalarTower.algebraMap_apply K k[X] (RatFunc k)]; exact aevalEqEvalEval _
  set φ : k[X] →ₐ[K] RatFunc k := IsScalarTower.toAlgHom K k[X] (RatFunc k) with hφ
  set W : WittVector p k[X] →+* WittVector p (RatFunc k) := WittVector.map (φ : k[X] →+* RatFunc
      k) with hW
  have hWcImpl : ∀ a j, (W a).coeff j = algebraMap k[X] (RatFunc k) (a.coeff j) := fun a j => rfl
  have dependsOnInProof_14 : ∀ a, WittVectorDegrees.AnalyticAtCondition Φ 0 m (W a) := fun a j _ => by rw [hWcImpl, zero_mul]; exact aevalEqEvalEval _
  have hE : ∀ i, e i + m + 1 ≤ ∑ i, e i + m + 1 := fun i => by
    have := Finset.single_le_sum (f := e) (fun j _ => Nat.zero_le (e j)) (Finset.mem_univ i)
    omega
  have key := WittVectorDegrees.MemSupportedPoleTheory.centerInvariant (Z := W u) (S := fun i => W (y i)) (η := fun _ =>
      0) hΦ hk hP b he hE (dependsOnInProof_14 u)
    (by rw [hWcImpl, hu]) (fun i => dependsOnInProof_14 _) (fun i => hunit _ (hy i)) (fun _ => WittVectorDegrees.AnalyticAtCondition.aevalIff) hM
  have hptImpl : (fun i => W (WittVectorDegrees.arithmeticActionImpl (B' b) (fun i => u ^ e i * y i) i)) =
      WittVectorDegrees.arithmeticActionImpl (B' b) (fun i => W u ^ e i * W (y i) + (fun _ => (0 : WittVector p (RatFunc k)))
          i) := by
    funext i
    rw [hW, WittVectorDegrees.wittVectorEqArithmeticAction]
    congr 2
    funext i
    simp
  rw [← hptImpl, ← WittVectorDegrees.subfieldIdentity φ] at key
  exact key

variable (m N) in
private def elimInr_12 : elimInr fun _ : Fin (N + 1) => m + 1 := ⟨(0, 0), Nat.succ_pos m⟩

variable (K m N) in
private def aevalElimInr : (idealMvPowerSeries K fun _ : Fin (N + 1) => m + 1) →ₐ[K] (idealMvPowerSeries K fun _ : Fin (N + 1) => m + 1)[X] :=
  aeval fun v => if v = elimInr_12 m N then Polynomial.X else Polynomial.C (X v)

private theorem evalEqQ_2 (Q : idealMvPowerSeries K fun _ : Fin (N + 1) => m + 1) : (aevalElimInr K m N Q).eval (X (elimInr_12 m
    N)) = Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [aevalElimInr]
  | add Q R hQ hR => rw [map_add, Polynomial.eval_add, hQ, hR]
  | mul_X Q v hQ =>
    rw [map_mul, Polynomial.eval_mul, hQ, aevalElimInr, aeval_X]
    split_ifs with h
    · rw [h, Polynomial.eval_X]
    · rw [Polynomial.eval_C]

private theorem mLeElimInr {Q : idealMvPowerSeries K fun _ : Fin (N + 1) => m + 1} {M : ℕ} (h :
    Polynomial.X ^ M ∣ aevalElimInr K m N Q)
    {a : ProjectiveVarietiesCondition fun _ : Fin (N + 1) => m + 1} (ha : a ∈ Q.support) : M ≤ a (elimInr_12 m N) := by
  obtain ⟨R, hR⟩ := h
  have hQ : Q = X (elimInr_12 m N) ^ M * R.eval (X (elimInr_12 m N)) := by
    rw [← evalEqQ_2 Q, hR, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  rw [mem_support_iff, hQ, X_pow_eq_monomial, coeff_monomial_mul'] at ha
  have hle : Finsupp.single (elimInr_12 m N) M ≤ a := by
    by_contra hn
    exact ha (ite_eq_right hn)
  exact Finsupp.single_le_iff.1 hle

variable (K m N) in
private abbrev FractionRingCarrier_3 : Type := FractionRing (idealMvPowerSeries K fun _ : Fin (N + 1) => m + 1)

variable (K m N) in
private def polynomialMapAlgHom_2 : (idealMvPowerSeries K fun _ : Fin (N + 1) => m + 1) →ₐ[K] (FractionRingCarrier_3 K m N)[X] :=
  (Polynomial.mapAlgHom (IsScalarTower.toAlgHom K (idealMvPowerSeries K fun _ : Fin (N + 1) => m + 1) (FractionRingCarrier_3 K m
      N))).comp
    (aevalElimInr K m N)

private theorem algebraMapIdentity_217 (Q : idealMvPowerSeries K fun _ : Fin (N + 1) => m + 1) :
    polynomialMapAlgHom_2 K m N Q = (aevalElimInr K m N Q).map (algebraMap _ (FractionRingCarrier_3 K m N)) := rfl

private theorem mLeElimInr_2 {Q : idealMvPowerSeries K fun _ : Fin (N + 1) => m + 1} {M : ℕ}
    (h : Polynomial.X ^ M ∣ polynomialMapAlgHom_2 K m N Q) {a : ProjectiveVarietiesCondition fun _ : Fin (N + 1) => m + 1} (ha : a ∈
        Q.support) :
    M ≤ a (elimInr_12 m N) := by
  refine mLeElimInr ?_ ha
  rw [← Polynomial.map_dvd_map (algebraMap _ (FractionRingCarrier_3 K m N)) (IsFractionRing.injective _ _)
    (Polynomial.monic_X_pow M), Polynomial.map_pow, Polynomial.map_X]
  exact h

private theorem elimInrEqPolynomial : polynomialMapAlgHom_2 K m N (X (elimInr_12 m N)) = Polynomial.X := by
  rw [algebraMapIdentity_217, aevalElimInr, aeval_X, ite_eq_left rfl, Polynomial.map_X]

private theorem evalNeZero_28 {v : elimInr fun _ : Fin (N + 1) => m + 1} (hvImpl : v ≠ elimInr_12 m N) :
    (polynomialMapAlgHom_2 K m N (X v)).eval 0 ≠ 0 := by
  rw [algebraMapIdentity_217, aevalElimInr, aeval_X, ite_eq_right hvImpl, Polynomial.map_C, Polynomial.eval_C]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero v)

private theorem wittVectorEqSuccPos {S : Type} [CommRing S] (φ : (idealMvPowerSeries K fun _ : Fin (N + 1) => m
    + 1) →+* S)
    (l : Fin (N + 1)) :
    (WittVector.map φ (aevalIdentity p (fun _ : Fin (N + 1) => m + 1) K l)).coeff 0 = φ (X ⟨(l, 0),
        Nat.succ_pos m⟩) := by
  rw [WittVector.map_coeff, aevalIdentity, WittVector.coeff_mk, dif_pos (Nat.succ_pos m)]

private theorem sumLeElimInr [CharP K p] {q μ₁ μ₂ T : ℕ} {B' : Fin q → Matrix (Fin N) (Fin N)
    (WittVector p K)}
    {Q : idealMvPowerSeries K fun _ : Fin N => m + 1}
    (hP : WittVectorDegrees.elimInProof_2 B' m μ₁ μ₂ T (rename (fun v : elimInr (fun _ : Fin N => m + 1) => v.1) Q)) (b : Fin q)
    {e : Fin N → ℕ} {i0 : Fin N} (he : ¬ p ∣ e i0) {a : ProjectiveVarietiesCondition fun _ : Fin (N + 1) => m + 1}
    (ha : a ∈ (ev K _ (aevalIdentitySucc p K m N e) (ev K _ (wittVectorAevalIdentity p K m N (B' b)) Q)).support) :
    μ₁ * ∑ i, e i - (μ₂ + 2 * T * ∑ i, e i) ≤ a (elimInr_12 m N) := by
  refine mLeElimInr_2 ?_ ha
  have h1 := arithmeticActionIdentity_118 ((polynomialMapAlgHom_2 K m N).comp (ev K _ (aevalIdentitySucc p K m N e)))
    (fun i => WittVector.map (polynomialMapAlgHom_2 K m N : (idealMvPowerSeries K fun _ : Fin (N + 1) => m + 1) →+* (FractionRingCarrier_3 K m
        N)[X]) (aevalIdentitySucc p K m N e i))
    (fun i j hj => by erw [AlgHom.comp_apply, depEqCoeff]; rfl) (B' b) Q
  rw [AlgHom.comp_apply] at h1
  have h2 : (fun i => WittVector.map (polynomialMapAlgHom_2 K m N : (idealMvPowerSeries K fun _ : Fin (N + 1) => m + 1) →+* (FractionRingCarrier_3 K
      m N)[X]) (aevalIdentitySucc p K m N e i)) =
      fun i => WittVector.map (polynomialMapAlgHom_2 K m N : (idealMvPowerSeries K fun _ : Fin (N + 1) => m + 1) →+* (FractionRingCarrier_3 K m
          N)[X]) (aevalIdentity p _ K 0) ^ e i *
        WittVector.map (polynomialMapAlgHom_2 K m N : (idealMvPowerSeries K fun _ : Fin (N + 1) => m + 1) →+* (FractionRingCarrier_3 K m N)[X]) (aevalIdentity
            p _ K i.succ) := by
    funext i
    simp only [aevalIdentitySucc, map_mul, map_pow]
  rw [h1, h2]
  refine polynomialDvdArithmeticAction_3 hP b he ?_ fun i => ?_
  · rw [wittVectorEqSuccPos]; exact elimInrEqPolynomial
  · rw [wittVectorEqSuccPos]
    exact evalNeZero_28 fun h => Fin.succ_ne_zero i (congrArg (fun w : elimInr (fun _ : Fin (N + 1) =>
        m + 1) => w.1.1) h)
end Points

section Main
variable {p : ℕ} [Fact p.Prime] {m N : ℕ}

omit [Fact (Nat.Prime p)] in
private theorem finsuppEqDep_2 (a : ProjectiveVarietiesCondition fun _ : Fin N => m + 1) :
    Finsupp.weight (elimInrDep_3 p) a = (XNeZeroWeightTheory.wt p a : ℤ) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, elimInrDep_3, XNeZeroWeightTheory.wt, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_sum,
    Nat.cast_mul, Nat.cast_pow]

private theorem finsuppIdentity_85 (a : ProjectiveVarietiesCondition fun _ : Fin N => m + 1) :
    asIdealEqP p 1 a = (Finsupp.weight (elimInrDep_3 p) a : ℝ) / (p : ℝ) ^ m := by
  rw [XNeZeroWeightTheory.sumIdentity_14, finsuppEqDep_2, Int.cast_natCast]

omit [Fact (Nat.Prime p)] in
private theorem finsuppIdentity_67 (a : ProjectiveVarietiesCondition fun _ : Fin N => m + 1) :
    Finsupp.weight (WittVectorDegrees.depInProof_15 p) (a.mapDomain fun v => v.1) = XNeZeroWeightTheory.wt p a := by
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  simp only [XNeZeroWeightTheory.wt, Finsupp.weight_apply, WittVectorDegrees.depInProof_15]

private theorem mapDomainMemRename {K : Type} [Field K] {R : idealMvPowerSeries K fun _ : Fin N => m + 1}
    {a : ProjectiveVarietiesCondition fun _ : Fin N => m + 1} (ha : a ∈ R.support) :
    a.mapDomain (fun v => v.1) ∈ (rename (fun v : elimInr (fun _ : Fin N => m + 1) => v.1)
        R).support := by
  have hinj : Function.Injective fun v : elimInr (fun _ : Fin N => m +
      1) => v.1 := Subtype.val_injective
  rw [support_rename_of_injective hinj]
  exact Finset.mem_image_of_mem _ ha
end Main

theorem hcArithmetic : PrimeCharPCondition_145 := by
  classical
  intro p _ K _ _ N q r₁ b c' l m T subringMvPolynomial_2 _ hr hb hc' hm hT
  have hA := MulLtMulRightRpowPosTheory.unfoldOneLePow N (q + 1) b c' (l + 3) hb hc'
  rw [← hm] at hA
  obtain ⟨P, hP, hlo⟩ := existsElimArithmeticAction hA p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K subringMvPolynomial_2
  obtain ⟨Q, rfl⟩ := XNeZeroWeightTheory.elimInrIffLab hP.supp
  have hQ : Q ≠ 0 := fun h => hP.ne (by rw [h, map_zero])
  obtain ⟨a₀, ha₀⟩ : Q.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]; exact hQ
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  set n₀ : ℤ := Finsupp.weight (elimInrDep_3 p) a₀ with hn₀
  refine ⟨weightedHomogeneousComponent (elimInrDep_3 p) n₀ Q, asIdealEqP p 1 a₀, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h' : a₀ ∈ (weightedHomogeneousComponent (elimInrDep_3 p) n₀ Q).support := by
      rw [support_weightedHomogeneousComponent, Finset.mem_filter]; exact ⟨ha₀, rfl⟩
    rw [h] at h'
    simp at h'
  · refine depIffSupport_2.2 fun a ha => ?_
    rw [support_weightedHomogeneousComponent, Finset.mem_filter] at ha
    rw [finsuppIdentity_85, finsuppIdentity_85, ha.2]
  · have h := hP.deg _ (mapDomainMemRename ha₀)
    rw [finsuppIdentity_67] at h
    rw [XNeZeroWeightTheory.sumIdentity_14, div_le_iff₀ hq]
    calc (XNeZeroWeightTheory.wt p a₀ : ℝ) ≤ ((N * ((l + 3 + (b + 1 + 2 * c')) * (T * p ^ m)) : ℕ) :
           ℝ) :=
          Nat.cast_le.2 h
      _ = _ := by push_cast; ring
  · intro f i
    rw [weightedHomogeneousComponentInProof_5]
    refine depIffSupport_3.2 fun a ha => ?_
    have hmem := mapDomainMemRename (weightedHomogeneousComponentSubset _ _ _ ha)
    rw [arithmeticActionIdentity_118 (rename fun v : elimInr (fun _ : Fin N => m + 1) => v.1) (WittVectorDegrees.aevalIdentity p K)
      (fun i j hj => by simp only [WittVectorDegrees.aevalIdentity, WittVector.coeff_mk]; exact rename_X _ _) (subringMvPolynomial_2
          f) Q] at hmem
    have h := hlo f i _ hmem
    rw [XNeZeroWeightTheory.finsuppIdentity_14, le_div_iff₀ hq]
    calc ((l : ℝ) + 3) * T * (p : ℝ) ^ m = (((l + 3) * (T * p ^ m) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ _ := Nat.cast_le.2 h
  · intro f e he torsionPoints_2
    rw [weightedHomogeneousComponentInProof_5, weightedHomogeneousComponentInProof_3, submoduleInProof_130, mem_restrictSupport_iff]
    intro a ha
    have ha' := weightedHomogeneousComponentSubset _ _ _ ha
    obtain ⟨i0, hi0Impl⟩ := Function.ne_iff.1 he
    have hp : ¬ p ∣ e i0 := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hi0Impl) ((torsionPoints_2 i0).trans_lt hr)
    have h := tsub_le_iff_right.1 (sumLeElimInr hP f hp ha')
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    show _ ≤ ((a (elimInr_12 m N) : ℕ) : ℝ) / (p : ℝ) ^ m
    rw [le_div_iff₀ hq]
    push_cast
    linarith

end ExplicitBounds.SubspaceTheorem
