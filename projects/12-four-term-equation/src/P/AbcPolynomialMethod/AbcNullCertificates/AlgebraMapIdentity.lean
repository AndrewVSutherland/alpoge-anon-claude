import P.AbcPolynomialMethod.AbcNullCertificates.PrimeSubfieldCondition
import P.AbcPolynomialMethod.AllDegreesAbcConstants.SigDiff

noncomputable section
namespace Arithmetic.A
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard
open ArithmeticProofFramework.PrimePowerModules (sig)
open ArithmeticProofFramework.PrimePowerModules.RadicalEqProdPrimeFactorsRadicalTheory (ex mulMemBall)

namespace SigCoeffMonomialMulTheory

theorem mvPolynomialIdentity_26 {A B ι : Type} [CommRing A] [CommRing B] (φ : A →+* B) (u : ι → A) (f : MvPolynomial ι ℤ) :
    φ (aeval u f) = aeval (fun i => φ (u i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem depIdentity_18 {ι κ S : Type} [CommRing S] [Algebra K S] {n : ℕ} (z : Pt p ι S) (f : κ → MvPolynomial ι ℤ)
    (Q : idealMvPowerSeries K fun _ : κ => n) :
    ev K (fun _ : ι => n) z (ev K (fun _ : κ => n) (fun k => aeval (aevalIdentity p (fun _ : ι => n) K) (f k)) Q) =
      ev K (fun _ : κ => n) (fun k => aeval z (f k)) Q := by
  rw [subfieldIdentity]
  refine DFunLike.congr_fun (evalIdentity_5 fun k => ?_) Q
  rw [Pt.map, mvPolynomialIdentity_26, mvPolynomialIdentity_26, mvPolynomialIdentity_26]
  congr 2
  funext i
  exact wittVectorIdentity_2 (K := K) (dep := fun _ : ι => n) z i

theorem mBound_7 {ι : Type} {dep : ι → ℕ} {A : idealMvPowerSeries K dep} {v : elimInr dep} {M : ℕ} (h : X v ^ M ∣ A) {a : ProjectiveVarietiesCondition dep}
    (ha : a ∈ A.support) : M ≤ a v := by
  classical
  obtain ⟨B, rfl⟩ := h
  obtain ⟨b, hb, c, -, rfl⟩ := supportEqAdd ha
  rw [X_pow_eq_monomial] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp

theorem finsuppMemSupport_2 {ι : Type} {dep : ι → ℕ} {Q : idealMvPowerSeries K dep} (v : elimInr dep) (k : ℕ) {a : ProjectiveVarietiesCondition dep}
    (ha : a ∈ Q.support) : Finsupp.single v k + a ∈ (X v ^ k * Q).support := by
  rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
  exact mem_support_iff.1 ha

theorem coeffDvdSig {S : Type} [CommRing S] [Algebra K S] {m e M : ℕ} {v : Fin 3} {g : ℝ} (z : Pt p (Fin 3) S)
    {Q : idealMvPowerSeries K (depInProof 2 (m + 1))} (hQ : ev K _ (sigInProof p K m v e) Q ∈ submoduleInProof_101 p K m g) (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) :
    (z 1).coeff 0 ^ M ∣ ev K (depInProof 2 (m + 1)) (fun k => sig v e z (SigDepTheory.differentiableOnIdentity k)) Q := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : X (succPos m) ^ M ∣ ev K _ (sigInProof p K m v e) Q := SigDepTheory.powDvdA_2 fun a ha => by
    have h2 : g ≤ (a (succPos m) : ℝ) / (p : ℝ) ^ m := hQ ha
    rw [le_div_iff₀ (by positivity)] at h2
    exact_mod_cast hM.trans h2
  have h2 := map_dvd (ev K (depInProof 3 (m + 1)) z) h1
  have key : ∀ {A : Type} [CommRing A] (y : Fin 3 → A) (k : Fin 2),
      aeval y (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (SigDepTheory.differentiableOnIdentity k)) = sig v e y (SigDepTheory.differentiableOnIdentity k) := by
    intro A _ y k
    have := SigDepTheory.sigIdentity v e (aeval y : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] A).toRingHom X k
    simpa using this
  have h3 : sigInProof p K m v e = fun k => aeval (aevalIdentity p (depInProof 3 (m + 1)) K)
      (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (SigDepTheory.differentiableOnIdentity k)) := by
    funext k
    rw [key]
    fin_cases k <;> rfl
  rw [map_pow, depEqCoeff, h3, depIdentity_18] at h2
  simp only [key] at h2
  exact h2

variable {r m : ℕ}

theorem aevalIdentityIdentity_51 (y : LtImpl r) : (aevalIdentity p (arithmeticInProof_2 r m) K y).coeff 0 = X (elimInr_44 y) := by
  simp [aevalIdentity, WittVector.coeff_mk, elimInr_44]

theorem powIdentity_367 (y : LtImpl r) : grpOver_2 p K r m y = X (elimInr_44 y) ^ p ^ m := by
  rw [grpOver_2, grpOver, aeval_X, aevalIdentityIdentity_51]
  rfl

theorem polynomialIdentity_85 {y : LtImpl r} (h0 : y ≠ LtImpl.aevalEqCoeff) (h1 : y ≠ LtImpl.b0Impl) : isoLin p K r m (X (elimInr_44 y)) = X (elimInr_44 y) := by
  rw [isoLin, depEqCoeff]
  show (if y = LtImpl.aevalEqCoeff then _ else if y = LtImpl.b0Impl then _ else aevalIdentity p (arithmeticInProof_2 r m) K y).coeff 0 = _
  rw [if_neg h0, if_neg h1, aevalIdentityIdentity_51]

variable (p K r m) in
def algebraMapIdentity : Pt p (Fin 2) (idealMvPowerSeries K (arithmeticInProof_2 r m)) :=
  ![aevalIdentity p (arithmeticInProof_2 r m) K LtImpl.coeffGt ^ r * aeval (aevalIdentity p (arithmeticInProof_2 r m) K) (mvPolynomialInProof_269 r),
    aevalIdentity p (arithmeticInProof_2 r m) K LtImpl.eighthPowerDifference ^ r * aeval (aevalIdentity p (arithmeticInProof_2 r m) K) (mvPolynomialInProof_246 r)]

theorem addIdentity_1272 (P : idealMvPowerSeries K (depInProof 2 (m + 1))) :
    isoLin p K r m (ev K (depInProof 2 (m + 1)) (aevalIdentityCoeffGt p K r m) P) = ev K (depInProof 2 (m + 1)) (algebraMapIdentity p K r m + aevalIdentityCoeffGt p K r m) P := by
  have h1 : aevalIdentityCoeffGt p K r m = fun k => aeval (aevalIdentity p (arithmeticInProof_2 r m) K)
      ((![X LtImpl.coeffGt ^ r * X LtImpl.aevalEqCoeff, X LtImpl.eighthPowerDifference ^ r * X LtImpl.b0Impl] : Fin 2 → MvPolynomial (LtImpl r) ℤ) k) := by
    funext k
    fin_cases k <;> simp [aevalIdentityCoeffGt]
  conv_lhs => rw [h1, isoLin, depIdentity_18]
  congr 2
  funext k
  fin_cases k
  · simp [algebraMapIdentity, aevalIdentityCoeffGt]
    ring
  · simp [algebraMapIdentity, aevalIdentityCoeffGt]
    ring

theorem univInProof_27 (k : Fin 2) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_10 (arithmeticInProof_2 r m) K (m + 1) {LtImpl.aevalEqCoeff, LtImpl.b0Impl} (0 : Pt p (LtImpl r) K)) (-1) m (aevalIdentityCoeffGt p K r m k) := by
  have h : ∀ y : LtImpl r, WittVectorDegrees.AnalyticAtCondition (depInProof_10 (arithmeticInProof_2 r m) K (m + 1) {LtImpl.aevalEqCoeff, LtImpl.b0Impl} (0 : Pt p (LtImpl r) K))
      (if y ∈ ({LtImpl.aevalEqCoeff, LtImpl.b0Impl} : Finset (LtImpl r)) then -1 else 0) m (aevalIdentity p (arithmeticInProof_2 r m) K y) := fun y => by
    have := depMembership_9 (dep := arithmeticInProof_2 r m) (K := K) (n := m + 1) {LtImpl.aevalEqCoeff, LtImpl.b0Impl} (0 : Pt p (LtImpl r) K) y
      (Nat.lt_succ_self m)
    simpa [Pt.map] using this
  fin_cases k
  · exact (((h LtImpl.coeffGt).pow r).mul (h LtImpl.aevalEqCoeff)).of_eqImpl (by simp)
  · exact (((h LtImpl.eighthPowerDifference).pow r).mul (h LtImpl.b0Impl)).of_eqImpl (by simp)

theorem sigIdentity_7 {A : Type} [CommRing A] (e : ℕ) (x y z : A) :
    (fun k => sig 0 e ![x, y, z] (SigDepTheory.differentiableOnIdentity k)) = ![y ^ e * z, x] ∧
    (fun k => sig 1 e ![x, y, z] (SigDepTheory.differentiableOnIdentity k)) = ![x, y ^ e * z] ∧
    (fun k => sig 2 e ![x, y, z] (SigDepTheory.differentiableOnIdentity k)) = ![y ^ e * z - x, x] := by
  refine ⟨?_, ?_, ?_⟩ <;> funext k <;> fin_cases k <;> rfl

theorem aevalIdentity_835 {A : Type} [CommRing A] (w : LtImpl r → A) (v : Fin 3) (j : Fin (r ^ 2 + 1)) : ∃ z : Fin 3 → A,
    z 1 = w (LtImpl.u v j) ∧ ![w LtImpl.coeffGt ^ r * aeval w (mvPolynomialInProof_269 r), w LtImpl.eighthPowerDifference ^ r * aeval w (mvPolynomialInProof_246 r)] =
      fun k => sig v (ex r j) z (SigDepTheory.differentiableOnIdentity k) := by
  have h3 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  obtain ⟨c, hc⟩ : ∃ c, aeval w (finrankEqSubmodule r v) = w (LtImpl.u v j) ^ ex r j * c := by
    rw [finrankEqSubmodule, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), map_mul, map_pow, aeval_X]
    exact ⟨_, rfl⟩
  have singleIdentity : aeval w (mvPolynomialInProof_269 r) = aeval w (finrankEqSubmodule r 0) *
      (aeval w (finrankEqSubmodule r 2) * w (LtImpl.q 1) + w LtImpl.eighthPowerDifference ^ r * aeval w (finrankEqSubmodule r 1) * w (LtImpl.q 2)) := by
    simp only [mvPolynomialInProof_269, map_mul, map_add, map_pow, aeval_X]
  have evalIdentity : aeval w (mvPolynomialInProof_246 r) = aeval w (finrankEqSubmodule r 1) *
      (aeval w (finrankEqSubmodule r 2) * w (LtImpl.q 0) - w LtImpl.coeffGt ^ r * aeval w (finrankEqSubmodule r 0) * w (LtImpl.q 2)) := by
    simp only [mvPolynomialInProof_246, map_mul, map_sub, map_pow, aeval_X]
  rcases h3 with rfl | rfl | rfl
  · refine ⟨![w LtImpl.eighthPowerDifference ^ r * aeval w (mvPolynomialInProof_246 r), w (LtImpl.u 0 j), c * w LtImpl.coeffGt ^ r *
      (aeval w (finrankEqSubmodule r 2) * w (LtImpl.q 1) + w LtImpl.eighthPowerDifference ^ r * aeval w (finrankEqSubmodule r 1) * w (LtImpl.q 2))], rfl, ?_⟩
    rw [(sigIdentity_7 _ _ _ _).1]
    congr 1
    rw [singleIdentity, hc]
    ring
  · refine ⟨![w LtImpl.coeffGt ^ r * aeval w (mvPolynomialInProof_269 r), w (LtImpl.u 1 j), c * w LtImpl.eighthPowerDifference ^ r *
      (aeval w (finrankEqSubmodule r 2) * w (LtImpl.q 0) - w LtImpl.coeffGt ^ r * aeval w (finrankEqSubmodule r 0) * w (LtImpl.q 2))], rfl, ?_⟩
    rw [(sigIdentity_7 _ _ _ _).2.1]
    congr 2
    rw [evalIdentity, hc]
    ring
  · refine ⟨![w LtImpl.eighthPowerDifference ^ r * aeval w (mvPolynomialInProof_246 r), w (LtImpl.u 2 j), c *
      (w LtImpl.coeffGt ^ r * aeval w (finrankEqSubmodule r 0) * w (LtImpl.q 1) + w LtImpl.eighthPowerDifference ^ r * aeval w (finrankEqSubmodule r 1) * w (LtImpl.q 0))], rfl, ?_⟩
    rw [(sigIdentity_7 _ _ _ _).2.2]
    congr 1
    rw [singleIdentity, evalIdentity, hc]
    ring

theorem volumeIdentity (v : Fin 3) (j : Fin (r ^ 2 + 1)) : ∃ z : Pt p (Fin 3) (idealMvPowerSeries K (arithmeticInProof_2 r m)),
    z 1 = aevalIdentity p (arithmeticInProof_2 r m) K (LtImpl.u v j) ∧ algebraMapIdentity p K r m = fun k => sig v (ex r j) z (SigDepTheory.differentiableOnIdentity k) :=
  aevalIdentity_835 (aevalIdentity p (arithmeticInProof_2 r m) K) v j

theorem logNonneg_22 {T e l s m x : ℝ} (hT : T = 8 * (m + 1) ^ 2) (he : 2 ≤ e) (hs : 0 ≤ s) (hm : 0 ≤ m) (hx : x ≤ 1) :
    (e - 1) * (T * (l - (2 * s + 1))) ≤ T * ((e - 1) * l - s * e) - (e + m + 1) * x := by
  have h1 : (e + m + 1) * x ≤ e + m + 1 := mul_le_of_le_one_right (by linarith) hx
  have h2 : 8 * m + 8 ≤ T := by nlinarith
  have h3 : (8 * m + 8) * (e - 1) ≤ T * (e - 1) := mul_le_mul_of_nonneg_right h2 (by linarith)
  have h4 : 0 ≤ T * (s * (e - 2)) := mul_nonneg (by linarith) (mul_nonneg hs (by linarith))
  have h5 : 0 ≤ m * (e - 2) := mul_nonneg hm (by linarith)
  nlinarith

theorem SubmoduleElimInrCondition.equivEqZero {s l : ℕ} {y : LtImpl r} (h0 : y ∉ ({LtImpl.aevalEqCoeff, LtImpl.b0Impl} : Finset (LtImpl r))) (h1 : ∀ v j, y ≠ LtImpl.u v j)
    {N : ℕ} {a : ProjectiveVarietiesCondition (arithmeticInProof_2 r m)} (h : SubmoduleElimInrCondition p r s l m (Finsupp.single (elimInr_44 y) N + a)) : SubmoduleElimInrCondition p r s l m a := by
  rcases h with h | h
  · left
    have e : asIdealEqP p (valuationLtOne_2 ({LtImpl.aevalEqCoeff, LtImpl.b0Impl} : Finset (LtImpl r))) (Finsupp.single (elimInr_44 (m := m) y) N) = 0 := by
      rw [asIdealEqP, Finsupp.weight_single]
      show N • (valuationLtOne_2 _ y * _) = 0
      rw [valuationLtOne_2, if_neg h0, zero_mul, smul_zero]
    rwa [mLeAdd, e, zero_add] at h
  · right
    intro v j hj
    have ne : elimInr_44 (m := m) (LtImpl.u v j) ≠ elimInr_44 y := fun e => h1 v j (congrArg (fun x => x.1.1) e).symm
    have := h v j hj
    rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne ne, zero_add] at this

end SigCoeffMonomialMulTheory
open SigCoeffMonomialMulTheory

theorem outPrime_21 : PrimeSubfieldCondition_39 := by
  classical
  intro p _ r s l m P Pt hr hl _ hP hE a ha
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 := congrArg (isoLin p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m) hE
  rw [addIdentity_1272, aevalIdentity_10 _ _ P subset_rfl, powIdentity_367, powIdentity_367, map_mul, map_pow, map_mul, map_pow, map_pow,
    polynomialIdentity_85 (by simp) (by simp), polynomialIdentity_85 (by simp) (by simp), mul_pow, ← pow_mul, ← pow_mul, mul_assoc] at h1
  have h2 := finsuppMemSupport_2 (elimInr_44 LtImpl.coeffGt) (p ^ m * submoduleUniv_2 r s l m)
    (finsuppMemSupport_2 (elimInr_44 LtImpl.eighthPowerDifference) (p ^ m * submoduleUniv_2 r s l m) ha)
  rw [← h1] at h2
  refine SubmoduleElimInrCondition.equivEqZero (y := LtImpl.eighthPowerDifference) (N := p ^ m * submoduleUniv_2 r s l m) (by simp) (by simp)
    (SubmoduleElimInrCondition.equivEqZero (y := LtImpl.coeffGt) (N := p ^ m * submoduleUniv_2 r s l m) (by simp) (by simp) ?_)
  generalize Finsupp.single (elimInr_44 LtImpl.coeffGt) (p ^ m * submoduleUniv_2 r s l m) + (Finsupp.single (elimInr_44 LtImpl.eighthPowerDifference) (p ^ m * submoduleUniv_2 r s l m) + a) = a'
    at h2 ⊢
  obtain ⟨I, -, hI⟩ := Finset.mem_biUnion.1 (support_sum h2)
  by_cases hd : 1 ≤ asIdealEqP p 1 I
  · left
    obtain ⟨b, -, c, hc, rfl⟩ := supportEqAdd hI
    have h3 := SigDepTheory.depMemSubmoduleDep_5 (dep := arithmeticInProof_2 r m) (fun _ => le_rfl) (univInProof_27 (p := p)
      (K := ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (r := r) (m := m)) I
    rw [depEqAlgHom, AlgHom.id_apply] at h3
    have h4 := depIffSupport_3.1 h3 c hc
    have h5 := degreeNonneg (p := p) (SigDepTheory.valueNonneg_21 ({LtImpl.aevalEqCoeff, LtImpl.b0Impl} : Finset (LtImpl r))) b
    rw [mLeAdd]
    linarith
  · right
    intro v j hj
    obtain ⟨z, hz, hb⟩ := volumeIdentity (p := p) (K := ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (m := m) v j
    have h3 := submoduleIffSig.1 ((pMemSubmodule.1 hP).2 v (ex r j) (by omega) (mulMemBall (by omega) j).2) I
    have h4 := coeffDvdSig (M := (ex r j - 1) * (submoduleInProof_26 m * (l - (2 * s + 1))) * p ^ m) z h3 (by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub hl]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := logNonneg_22 (T := submoduleInProof_26 m) (e := ex r j) (l := l) (s := s) (m := m) (x := asIdealEqP p 1 I)
        (by rw [submoduleInProof_26]; push_cast; ring) (by exact_mod_cast hj) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (not_le.1 hd).le
      rw [submoduleInProof_26] at this ⊢
      push_cast at this ⊢
      linarith)
    rw [hz, aevalIdentityIdentity_51, ← hb] at h4
    exact mBound_7 (h4.mul_right _) hI

end Arithmetic.A
