import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticAllDegreesFormCondition2
import P.AbcPolynomialMethod.AllDegreesAbc.DetNeZMod

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial ConstantTuple ConstantTuple.ContainsSpecialLinearNumberField Arithmetic.E.ConstantHAbcStatementCondition.OneMonomialZeroTheory
open Arithmetic.E.ConstantHAbcStatementCondition (ArithmeticCarrier aevalIff_5 mvPolynomialSupport zilberPinkHeightsIdentity traceEqMul inlInr_3 supportMonomial_2 aevalIdentityInl_3 submoduleInProof_111 submoduleInProof_141 pNeTotalDegree PrimeSubmoduleCondition PrimeRestrictSupportCondition PrimeWittVectorCondition_5 PrimeWittVectorCondition_7 arithmeticInProof_29 wittVector_5 inrInl_8)

theorem powPosCastPos : ArithmeticAllDegreesFormCondition_57 := by
  classical
  intro hH hΦ hB _ hP hR ι κ _ _ n s k hn ofNatCond τ u p _ ρ E hτ hρ
  rintro _ ⟨B, hMatrixBound_2, rfl⟩ A hA
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have law := hH ι Unit (m + 1) s k hn τ p (ResidueGeometry.PrimeFieldClosure p)
  have hAddIdentity_83 := fun l => Arithmetic.E.ConstantHAbcStatementCondition.CardMvPolynomialCondition_3.powLePowRightLeTransLe (m + 1) k τ l (hτ l).2
  have hw : ∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (zilberPinkHeightsIdentity (m + 1) k τ) a ≤ E i := fun i => (hρ i).2.1
  obtain ⟨dA, hHasFDerivAtContinuousLinear⟩ := (hΦ ι Unit (m + 1) s k hn τ p (ResidueGeometry.PrimeFieldClosure p) A).2.2.1 k (((m + 1 + 1) * k ^ 2 : ℕ) * k) hA
    (depIffSupport.2 fun a ha => (supportIdentitySumLeSumLe (ω' := fun _ => (((m + 1 + 1) * k ^ 2 : ℕ) : ℝ))
      (fun l => Nat.cast_le.2 (hAddIdentity_83 l)) a).trans (by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (depIffSupport.1 hA a ha) (Nat.cast_nonneg _))
        simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply, nsmul_eq_mul]
        exact Finset.sum_congr rfl fun v _ => by ring))
  have fac := aevalAevalEqEvalEval (r := evalWittVector_2 p (m + 1) (relativeLogHeightImpl (s := s) (m + 1) k τ E ρ u)) (c := k * ((m + 1 + 1) * k ^ 2))
    (fun i => (hρ i).2.2.trans (le_of_eq (by ring)))
    (fun i => hB ι Unit (m + 1) s k τ p (ResidueGeometry.PrimeFieldClosure p) (E i)) (hR ι κ (m + 1) s k τ u p ρ E hw)
  have phi := hP ι κ (m + 1) s k hn τ u p ρ E hw
  have logBound : k * ((m + 1 + 1) * k ^ 2) * (2 * k) + (m + 1 + 1) * k ^ 2 * k + 3 * ((m + 1) * k) ≤ arithmeticInProof_29 (m + 1) k := by
    have finrankEqSubmodule : ∀ a ≤ 5, (m + 2) * k ^ a ≤ (m + 2) * k ^ 5 := fun a ha =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
    have h2 := finrankEqSubmodule 4 (by norm_num)
    have h3 := finrankEqSubmodule 3 (by norm_num)
    have h4 := finrankEqSubmodule 1 (by norm_num)
    rw [arithmeticInProof_29, mvPolynomialSupport]
    nlinarith
  have factorialBound : 2 * k ≤ traceEqMul k := by
    have := Nat.le_self_pow (show 8 ≠ 0 by norm_num) k
    rw [traceEqMul]
    omega
  generalize aevalIdentityInl_3 (s := s) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) (m + 1) k τ = Φ at dA hHasFDerivAtContinuousLinear phi ⊢
  generalize hz : (Sum.elim (fun i => wittVector_5 (ι := ι) (φ := Unit) (s := s) p (ResidueGeometry.PrimeFieldClosure p) (m + 1) (E i))
    fun i => WittVector.map (pNeTotalDegree (ResidueGeometry.PrimeFieldClosure p) (m + 1) m.succ_pos).toRingHom
      (evalWittVector_2 p (m + 1) (relativeLogHeightImpl (s := s) (m + 1) k τ E ρ u) (.inl i))) = z at fac
  have e : Φ (ev (ResidueGeometry.PrimeFieldClosure p) _ (evalWittVector_2 p (m + 1) ρ) B) = ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : κ ⊕ κ => m + 1) z
      (ev (ResidueGeometry.PrimeFieldClosure p) _ (fun i => aevalIdentity p (fun _ : κ ⊕ κ => m + 1) (ResidueGeometry.PrimeFieldClosure p) (.inl i) *
        aevalIdentity p (fun _ : κ ⊕ κ => m + 1) (ResidueGeometry.PrimeFieldClosure p) (.inr i)) B) := by
    rw [subfieldIdentity, subfieldIdentity]
    refine DFunLike.congr_fun (evalIdentity_5 fun i => ?_) B
    have t := fun y => wittVectorIdentity_2 (K := ResidueGeometry.PrimeFieldClosure p) (dep := fun _ : κ ⊕ κ => m + 1) z y
    have t1 := WittVectorDegrees.wittVectorIffCoeff.2 fun j hj => (phi i j (Nat.lt_succ_of_le hj)).1
    have t2 : WittVector.truncate (m + 1) (z (.inr i)) = WittVector.truncate (m + 1)
        (eval₂ (WittVector.map C) (inrInl_8 p (ResidueGeometry.PrimeFieldClosure p) (m + 1))
          (mvPolynomialInProof_76 (s := s) (zilberPinkHeightsIdentity (m + 1) k τ) (E i) (ρ i))) :=
      WittVectorDegrees.wittVectorIffCoeff.2 fun j hj => by rw [← hz]; exact (phi i j (Nat.lt_succ_of_le hj)).2
    refine t1.trans ?_
    simp only [Pt.map] at t ⊢
    rw [map_mul, map_mul, map_mul, t, t, t2, ← hz]
    rfl
  obtain ⟨Z, hZImpl⟩ : ∃ Z : Submodule (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ArithmeticCarrier ι Unit s => m + 1), ∀ X, X ∈ Z ↔
      X * Φ A ∈ submoduleDep p _ _ (inlInr_3 (m + 1) k τ) (arithmeticInProof_29 (m + 1) k) ∧ supportMonomial_2 p _ (m + 1) k hn τ (arithmeticInProof_29 (m + 1) k) (X * Φ A) ∈
        submoduleInProof_15 p _ (m + 1) (traceEqMul k) (evalWittVector_2 p (m + 1) (relativeLogHeightImpl (s := s) (m + 1) k τ E ρ u)) *
          submoduleDep p _ _ 1 (2 * (arithmeticInProof_29 (m + 1) k : ℝ)) :=
    ⟨(submoduleDep p _ _ (inlInr_3 (m + 1) k τ) (arithmeticInProof_29 (m + 1) k) ⊓
      (submoduleInProof_15 p _ (m + 1) (traceEqMul k) (evalWittVector_2 p (m + 1) (relativeLogHeightImpl (s := s) (m + 1) k τ E ρ u)) *
        submoduleDep p _ _ 1 (2 * (arithmeticInProof_29 (m + 1) k : ℝ))).comap ({
          toFun := supportMonomial_2 p _ (m + 1) k hn τ (arithmeticInProof_29 (m + 1) k)
          map_add' := fun F G => (law _ 0 F G).2.2.1
          map_smul' := fun c F => (law _ 0 F F).2.2.2.1 c } : _ →ₗ[ResidueGeometry.PrimeFieldClosure p] _)).comap
      (LinearMap.mulRight _ (Φ A)), fun _ => Iff.rfl⟩
  rw [AlgHom.toLinearMap_apply, map_mul, ← hZImpl, e]
  refine ContainsSpecialLinearNumberField.tensorProductMemAdjoin _ fun a ha => ?_
  have lo := depIffSupport_3.1 (aevalIdentityMemMul hMatrixBound_2).1 a ha
  have hi := depIffSupport.1 (aevalIdentityMemMul hMatrixBound_2).2 a ha
  obtain ⟨N, β, a', e1, e2, e3Impl, e4, e5, e6⟩ := fac a
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have mvPolynomialInProof : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have n1 : (N : ℝ) / (p : ℝ) ^ m ≤ (k * ((m + 1 + 1) * k ^ 2) : ℕ) * ((2 : ℕ) * (k : ℝ)) :=
    ((div_le_iff₀ hp).2 e4).trans (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _))
  have n0 : 0 ≤ (N : ℝ) / (p : ℝ) ^ m := by positivity
  have n2Impl := mul_le_mul_of_nonneg_left hi m0
  have scInProof_2 := (Nat.cast_le (α := ℝ)).2 logBound
  have q1Impl : (0 : ℝ) ≤ (m + 1 + 1) * k ^ 2 * k := by positivity
  have q2Impl : (0 : ℝ) ≤ m * k := by positivity
  push_cast at n1 n2Impl scInProof_2 dA hHasFDerivAtContinuousLinear hi
  obtain ⟨N', hN'⟩ : ∃ N', p ^ m * arithmeticInProof_29 (m + 1) k = N + N' := Nat.exists_eq_add_of_le (by
    have : (N : ℝ) ≤ arithmeticInProof_29 (m + 1) k * (p : ℝ) ^ m := (div_le_iff₀ hp).1 (by linarith)
    rw [mul_comm]
    exact_mod_cast this)
  have toNNRealSubmodule : (N' : ℝ) / (p : ℝ) ^ m = arithmeticInProof_29 (m + 1) k - N / (p : ℝ) ^ m := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hp.ne', add_comm, mul_comm]
    exact_mod_cast hN'.symm
  have w1Impl := succPosMemAdd e2
  have w2Impl : β * Φ A ∈ submoduleDep p _ _ (inlInr_3 (m + 1) k τ) (N' / (p : ℝ) ^ m) := depBound_3 (by linarith) (mulMemDep e5 dA)
  rw [hZImpl, e1, mul_assoc]
  refine ⟨depBound_3 (by linarith) (mulMemDep (addIffInlInr.1 w1Impl) w2Impl), ?_⟩
  rw [supportMonomial_2, Nat.add_sub_cancel, hN', (law N N' _ _).1 w1Impl (addIffInlInr.2 w2Impl), (law N 0 0 _).2.2.2.2.2.2.2.2 e2]
  refine Submodule.mul_mem_mul ⟨monomial a' 1, ⟨depIffSupport_3.2 fun x hx => ?_, depIffSupport.2 fun x hx => ?_⟩, rfl⟩
    (depBound_3 ?_ ((law N' 0 _ 0).2.2.2.2.2.1 _ (mulMemDep e6 hHasFDerivAtContinuousLinear)))
  · rwa [Finset.mem_singleton.1 (support_monomial_subset hx), e3Impl]
  · rw [Finset.mem_singleton.1 (support_monomial_subset hx), e3Impl]
    refine ((supportIdentitySumLeSumLe (fun l => ?_) a).trans hi).trans (by exact_mod_cast factorialBound)
    unfold valuationLtOne_2
    split_ifs <;> simp
  · rw [Nat.add_sub_cancel]
    linarith

end Arithmetic.AllDegreesForm.WeightedHomogenization
