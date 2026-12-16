module

public import P.AbcPolynomialMethod.WittCoordinatePolynomials.Submodule

public import P.AbcPolynomialMethod.WittCoordinatePolynomials.RatFuncWittVector

@[expose] public section

noncomputable section

namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.XNeZeroWeightTheory

open MvPolynomial

open scoped Polynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

def matrixInProof_227 (A : Type) [CommRing A] : Fin 3 → Matrix (Fin 2) (Fin 2) A :=
  ![1, !![0, 1; 1, 0], !![1, -1; 0, 1]]

def fieldIdentity (A : Type) [CommRing A] : Fin 3 → Matrix (Fin 2) (Fin 2) A :=
  ![1, !![0, 1; 1, 0], !![1, 1; 0, 1]]

theorem matrixEqOne_39 (A : Type) [CommRing A] (v : Fin 3) : matrixInProof_227 A v * fieldIdentity A v = 1 := by
  fin_cases v <;> simp [matrixInProof_227, fieldIdentity, Matrix.mul_fin_two, Matrix.one_fin_two]

theorem arithmeticActionEqSub {S : Type} [CommRing S] [Algebra K S] (v : Fin 3) (a b : WittVector p S) :
    WittVectorDegrees.arithmeticActionImpl (matrixInProof_227 (WittVector p K) v) ![a, b] = ![![a, b, a - b] v, ![b, a, b] v] := by
  funext i
  fin_cases v <;> fin_cases i <;>
    simp [WittVectorDegrees.arithmeticActionImpl, WittVectorDegrees.coeffEqSupport, matrixInProof_227, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

theorem sigEqArithmeticAction {S : Type} [CommRing S] [Algebra K S] (φ : idealMvPowerSeries K (depInProof 3 (m + 1)) →+* S) (v : Fin 3)
    (e : ℕ) :
    Pt.map φ (sigInProof p K m v e) = WittVectorDegrees.arithmeticActionImpl (matrixInProof_227 (WittVector p K) v)
      ![Pt.map φ (aevalIdentity p _ K) 1 ^ e * Pt.map φ (aevalIdentity p _ K) 2, Pt.map φ (aevalIdentity p _ K) 0] := by
  rw [arithmeticActionEqSub]
  funext i
  fin_cases v <;> fin_cases i <;> simp [sigInProof, sig, Pt.map]

variable (K m) in
def totalDegreeEqAeval_2 : idealMvPowerSeries K (depInProof 3 (m + 1)) →ₐ[K] (idealMvPowerSeries K (depInProof 3 (m + 1)))[X] :=
  aeval fun v => if v = succPos m then Polynomial.X else Polynomial.C (X v)

theorem evalEqQ (Q : idealMvPowerSeries K (depInProof 3 (m + 1))) : (totalDegreeEqAeval_2 K m Q).eval (X (succPos m)) = Q := by
  have h : ((Polynomial.aeval (X (succPos m))).restrictScalars K).comp (totalDegreeEqAeval_2 K m) = AlgHom.id K _ := by
    ext v
    by_cases hvImpl : v = succPos m <;> simp [totalDegreeEqAeval_2, hvImpl]
  simpa [Polynomial.coe_aeval_eq_eval] using DFunLike.congr_fun h Q

theorem mLeSuccPos_2 {Q : idealMvPowerSeries K (depInProof 3 (m + 1))} {M : ℕ} (h : Polynomial.X ^ M ∣ totalDegreeEqAeval_2 K m Q)
    {a : ProjectiveVarietiesCondition (depInProof 3 (m + 1))} (ha : a ∈ Q.support) : M ≤ a (succPos m) := by
  obtain ⟨R, hR⟩ := h
  have hQ : Q = monomial (Finsupp.single (succPos m) M) 1 * R.eval (X (succPos m)) := by
    rw [← X_pow_eq_monomial, ← evalEqQ Q, hR]; simp
  rw [mem_support_iff, hQ, coeff_monomial_mul'] at ha
  split_ifs at ha with hle
  · simpa using Finsupp.le_def.1 hle (succPos m)
  · exact absurd rfl ha

variable (K m) in
abbrev IdealIndRenameBindData : Type := FractionRing (idealMvPowerSeries K (depInProof 3 (m + 1)))

variable (K m) in
def polynomialMapAlgHom : idealMvPowerSeries K (depInProof 3 (m + 1)) →ₐ[K] (IdealIndRenameBindData K m)[X] :=
  (Polynomial.mapAlgHom (IsScalarTower.toAlgHom K (idealMvPowerSeries K (depInProof 3 (m + 1))) (IdealIndRenameBindData K m))).comp (totalDegreeEqAeval_2 K m)

theorem algebraMapIdentity_224 (Q : idealMvPowerSeries K (depInProof 3 (m + 1))) :
    polynomialMapAlgHom K m Q = (totalDegreeEqAeval_2 K m Q).map (algebraMap _ (IdealIndRenameBindData K m)) := rfl

theorem mLeSuccPos {Q : idealMvPowerSeries K (depInProof 3 (m + 1))} {M : ℕ} (h : Polynomial.X ^ M ∣ polynomialMapAlgHom K m Q)
    {a : ProjectiveVarietiesCondition (depInProof 3 (m + 1))} (ha : a ∈ Q.support) : M ≤ a (succPos m) := by
  refine mLeSuccPos_2 ?_ ha
  rw [Polynomial.X_pow_dvd_iff] at h ⊢
  intro d hd
  have hd' := h d hd
  rw [algebraMapIdentity_224, Polynomial.coeff_map] at hd'
  exact IsFractionRing.injective _ (IdealIndRenameBindData K m) (by rw [hd', map_zero])

theorem aevalIdentityEqSuccPos_3 {S : Type} [CommRing S] (φ : idealMvPowerSeries K (depInProof 3 (m + 1)) →+* S) (l : Fin 3) :
    (Pt.map φ (aevalIdentity p (depInProof 3 (m + 1)) K) l).coeff 0 = φ (X ⟨(l, 0), Nat.succ_pos m⟩) := by
  simp [Pt.map, aevalIdentity]

theorem succPosEqPolynomial : polynomialMapAlgHom K m (X (succPos m)) = Polynomial.X := by
  simp [algebraMapIdentity_224, totalDegreeEqAeval_2]

theorem evalNeZero_16 {v : elimInr (depInProof 3 (m + 1))} (hvImpl : v ≠ succPos m) : (polynomialMapAlgHom K m (X v)).eval 0 ≠ 0 := by
  simpa [algebraMapIdentity_224, totalDegreeEqAeval_2, hvImpl] using
    (map_ne_zero_iff _ (IsFractionRing.injective (O K (depInProof 3 (m + 1))) (IdealIndRenameBindData K m))).2 (X_ne_zero v)

theorem addLeSuccPos [CharP K p] [Infinite K] {μ₁ μ₂ T : ℕ} {Q : idealMvPowerSeries K (depInProof 2 (m + 1))}
    (hP : WittVectorDegrees.elimInProof_2 (matrixInProof_227 (WittVector p K)) m μ₁ μ₂ T
      (rename (fun v : elimInr (depInProof 2 (m + 1)) => v.1) Q))
    (v : Fin 3) {e : ℕ} (he : ¬ p ∣ e) (I : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) {a : ProjectiveVarietiesCondition (depInProof 3 (m + 1))}
    (ha : a ∈ (ev K _ (sigInProof p K m v e) (D p K I Q)).support) :
    μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * wt p I ≤ a (succPos m) := by
  haveI : Infinite (IdealIndRenameBindData K m) := Infinite.of_injective _ (algebraMap K (IdealIndRenameBindData K m)).injective
  obtain ⟨φ, hφ⟩ : ∃ φ : idealMvPowerSeries K (depInProof 3 (m + 1)) →+* (IdealIndRenameBindData K m)[X], φ = polynomialMapAlgHom K m := ⟨_, rfl⟩
  have hNeInProof : ∀ l : Fin 3, l ≠ 1 → ((Pt.map φ (aevalIdentity p _ K) l).coeff 0).eval 0 ≠ 0 := by
    intro l hl
    rw [aevalIdentityEqSuccPos_3, hφ]
    exact evalNeZero_16 fun h => hl (congrArg (fun w : elimInr (depInProof 3 (m + 1)) => w.1.1) h)
  have hd := polynomialDvdArithmeticAction (k := IdealIndRenameBindData K m) (u := Pt.map φ (aevalIdentity p _ K) 1) (u' := Pt.map φ (aevalIdentity p _ K) 2)
    (l := Pt.map φ (aevalIdentity p _ K) 0) hP v (matrixEqOne_39 _ v) he
    (by rw [aevalIdentityEqSuccPos_3, hφ]; exact succPosEqPolynomial) (hNeInProof 2 (by decide)) (hNeInProof 0 (by decide)) I
  rw [← sigEqArithmeticAction φ v e, hφ, ← subfieldIdentity] at hd
  exact mLeSuccPos hd ha

theorem sumIdentity_14 {d : ℕ} (I : ProjectiveVarietiesCondition (depInProof d (m + 1))) : asIdealEqP p 1 I = (wt p I : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [asIdealEqP, wt, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [natDegreeBound, Pi.one_apply, one_mul, smul_eq_mul, nsmul_eq_mul, depInProof, Nat.cast_mul, Nat.cast_pow]
  field_simp
  ring

theorem finsuppIdentity_14 {d : ℕ} (i : Fin d) (a : ProjectiveVarietiesCondition (depInProof d (m + 1))) :
    asIdealEqP p (valuationLtOne_2 {i}) a =
      (Finsupp.weight (WittVectorDegrees.wittVector_8 p i) (a.mapDomain fun v : elimInr (depInProof d (m + 1)) => v.1) : ℝ) /
        (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [asIdealEqP, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index_inj (f := fun v : elimInr (depInProof d (m + 1)) => v.1)
      fun _ _ h => Subtype.ext h, Finsupp.sum, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [valuationLtOne_2, WittVectorDegrees.wittVector_8, natDegreeBound, Finset.mem_singleton, smul_eq_mul, nsmul_eq_mul, depInProof]
  split_ifs <;> push_cast <;> field_simp <;> ring

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.XNeZeroWeightTheory
