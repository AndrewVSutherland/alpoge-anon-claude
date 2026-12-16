import P.PadicFrobeniusMethod.PadicCompleteAlgebras.TotalDegreeEqAeval
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.LocalFrobeniusData.MvPolynomialTopCondition7
import P.PadicFrobeniusMethod.LocalFrobeniusData.MvPolynomialInstMax
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts
open Matrix PadicFrobenius PadicFrobenius.K PadicFrobenius.A Dt
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank OverSpecOpensData)
open MvPolynomial (X)
open Ideal (mem_span_singleton)
variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {M L L' : ℕ} {α : FlipCondition D.n ℚ} {κ : FlipCondition D.n (expAevalIdentity p)}
  {y : MatrixMvPolynomialCondition D.n ℝ} {γ : memPts D.n}
theorem dvdMulRightSubEqZero (epImpl : EtaleIsNoetherianRingCondition) : MvPolynomialTopCondition_72 := PureShimura.PadicFrobenius.SubgroupTopCondition.up ( mvPolynomialTop fun D 𝒞 p _ e _ h3 M c a m A _ j pa κ k => by
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  refine ⟨fun b _ x x' g i f i' f' P o o' r r' => sub_eq_zero.1 (isHausdorff pa fun n => ?_), ?_⟩
  · have := P n (X (.inl (f r)) * X (.inr (.inl (f' r'))) - X (.inl (f r')) * X (.inr (.inl (f' r)))) fun α y ξ finiteIndexInProof Γ _ t => by
      obtain ⟨γ, g, rfl⟩ := normLeMax_3 h3 l k t
      obtain ⟨-, -, E, E', u, u', -⟩ := t
      simp [val, mulIdentity_841 g o o' u (arithmeticActionMulIdentity γ y ▸ u') r r']
    simpa [val] using this
  obtain ⟨n, u, u', h, s⟩ := detIdentityIsSeparable epImpl h3 c m
  refine ⟨n, u, u', h, fun x x' g P v _ => ?_⟩
  have key : ∀ G, (∀ ξ, SubfieldCoprimeCondition (3 * M) κ 1 → val e a a e.ι ξ ξ 1 G = 0) → val e a a j x x' g G = 0 := fun G w => isHausdorff pa fun i => by
    have q : ∀ (B : Type) [CommRing B] (j : e.W →+* B) x x' g, val e a a j x x' g
        ((∑ l, X (.inl (u l)) * X (.inr (.inl (u' l)))) ^ i * G) = (∑ l, x (u l) * x' (u' l)) ^ i * val e a a j x x' g G :=
      fun B _ j x x' g => by simp [val, MvPolynomial.eval₂_sum]
    refine (v.pow i).dvd_mul_left.1 (q A j x x' g ▸ P i _ fun α y ξ finiteIndexInProof Γ _ t => ?_)
    obtain ⟨γ, g, rfl⟩ := normLeMax_3 h3 l k t
    obtain ⟨-, t, E, E', o, o', z⟩ := t
    rw [q]
    obtain d | ⟨g', rfl, d⟩ := s γ g ξ finiteIndexInProof y E E' o (arithmeticActionMulIdentity γ y ▸ o')
    · exact (pow_dvd_pow_of_dvd d i).mul_right _
    obtain rfl : Γ = 1 := Matrix.map_injective e.w.V.subtype_injective (gIdentity o (by
      beta_reduce
      rw [← z, d, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, mul_zero, pow_zero, one_smul]))
    rw [w ξ (expSym_2 (isSymmInProof t) (matrixInProof_200 g' mvPolynomialIsHomogeneous)), mul_zero]
    exact dvd_zero _
  refine ⟨RingHom.ext fun r => sub_eq_zero.1 ?_, Matrix.ext fun i i' => sub_eq_zero.1 ?_, by_contra fun z => ?_⟩
  · have := key (X (.inl r) - X (.inr (.inl r))) fun _ _ => by simp [val]
    rwa [val, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X] at this
  · have := key (X (.inr (.inr (i, i'))) - if i = i' then 1 else 0) fun _ _ => by by_cases z : i = i' <;> simp [val, one_apply, z]
    by_cases z : i = i' <;> simpa [val, one_apply, z] using this
  · simpa [val] using key 1 fun _ w => (z w).elim)
end PureShimura.PadicEtaleCharts
