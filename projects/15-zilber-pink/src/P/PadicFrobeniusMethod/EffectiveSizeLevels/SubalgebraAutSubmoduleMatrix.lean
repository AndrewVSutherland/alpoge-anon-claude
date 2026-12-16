import P.PadicFrobeniusMethod.WeightSupportedMatrices.SpanSingletonLeSpanSingletonX
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MatrixSubring3
import P.PadicFrobeniusMethod.EffectiveSizeLevels.SubringIsAdicComplete
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.submoduleInProof_18
open Matrix FrobeniusMatrices IsLocalRing
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
section
variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l}
theorem subalgebraAutSubmoduleMatrix (auImpl : ChevalleyGroups.MvPolynomialTopCondition_3) (σ : ChevalleyGroups.Std H) : PureShimuraBounds.Y.matrixInProof_7 ((PureShimuraBounds.Y.subringInProof_5 n).depGt ((PureShimuraBounds.Y.subringInProof_5 l).depGt (PureShimuraBounds.Y.subringInProof_5 H))) (PureShimuraBounds.Y.mvPolynomialInProof_3 2) PureShimuraBounds.Y.subringInProof_5 fun c => matrixInProof_61 H c := by
  obtain ⟨c, -, h⟩ := σ.matrixSubring_3
  obtain ⟨c', -, h'⟩ := auImpl n l H σ
  obtain ⟨𝒟, -, h'⟩ := h' ⊤
  replace h := h (c + c') (by omega)
  have primeInProof : ∀ {R : Type} [CommRing R], IsUnit ((c + c').factorial : R) → IsUnit (c'.factorial : R) := fun u =>
    isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial (by omega))) u
  have ok : ∀ {R : Type} [CommRing R], IsUnit ((c + c').factorial : R) → ChevalleyGroups.SubringLamCondition c' (⊤ : Subring R) := fun u =>
    (primeInProof u).exists_left_inv.imp fun _ b => ⟨trivial, b⟩
  have a1 : ∀ {R : Type} [CommRing R] {Λ} {g : FlipCondition n R}, IsUnit ((c + c').factorial : R) → g ∈ ChevalleyGroups.G H Λ ⊤ →
      DerivationSubmoduleDiagonalCondition H Λ g ∧ g⁻¹ ∈ ChevalleyGroups.G H Λ ⊤ := fun u m => ⟨⟨(h _ u).1.lieInProof_4 m, fun i j z => by_contra fun k => z (ChevalleyGroups.Decompositions.gMemSubmodule m i j k)⟩,
    ((h _ u).1.mulEqOne m).elim fun _ k => inv_eq_right_inv k.2.1 ▸ k.1⟩
  refine ⟨c + c', fun u => (h _ u).1.two, a1, fun {R _ _ Λ g} u a m => (h _ u).1.lift (h _ u).2 (residue R) residue_surjective a.1.2
    (mul_nonsing_inv _ (analyticAtGtDet a)) (fun i j k => by_contra fun z => k (a.2 i j z)) (fun i j k => by_contra fun z => k ((isAlgebraicValuation a).2 i j z))
    (Set.mem_of_eq_of_mem ((Matrix.ext fun i j => Ideal.Quotient.eq.2 (m i j)).trans (map_one (residue R).mapMatrix)) (one_mem _)),
    fun {R S _ _ _ _} τ g u a m => ?_⟩
  have u' : IsUnit ((c + c').factorial : S) := map_natCast τ _ ▸ u.map τ
  have t := (h _ u).1.two
  have q := h' R (ok u)
  have q' := (h' S (ok u') _).1 (aevalIdentity_7 a τ).1
  rw [ChevalleyGroups.valuationIdentityIdentity_5 (h _ u').1.two] at q'
  rw [ChevalleyGroups.valuationIdentityIdentity_5 t] at q
  obtain ⟨δ, ⟨d1, k, k1Impl, k2Impl⟩, -⟩ := (q g).1 a.1
  obtain ⟨δ', ⟨d2, k', k3, k4⟩, -⟩ := (q 1).1 (isUnitOneDiagonal (Λ := ⊤)).1
  have mp : ∀ {δ : FlipCondition n ℤ} {g k : FlipCondition n R}, (c'.factorial : R) • g = δ.map Int.cast * k →
      (c'.factorial : S) • τ.mapMatrix g = δ.map Int.cast * τ.mapMatrix k := fun e => by
    have := congrArg τ.mapMatrix e
    rw [map_mul, Nat.cast_smul_eq_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul S] at this
    exact this.trans (congrArg (· * _) (Matrix.ext fun _ _ => map_intCast τ _))
  obtain rfl := q'.unique ⟨d1, _, ChevalleyGroups.mapMatrixMemTop τ t k1Impl, mp k2Impl⟩ ⟨d2, _, mul_mem (ChevalleyGroups.mapMatrixMemTop τ t k3) m, by
    rw [← mul_assoc, ← mp k4, map_one, smul_mul_assoc, one_mul]⟩
  rw [show g = k'⁻¹ * k from gIdentity_2 (primeInProof u).isRegular (by
    rw [k2Impl, ← one_mul (k'⁻¹ * k), ← smul_mul_assoc, k4, mul_assoc, mul_nonsing_inv_cancel_left _ _ (analyticAtGtDet (a1 u k3).1)])]
  exact mul_mem (a1 u k3).2 k1Impl
end
variable {p m m' : ℕ} {e : Loc p} {Λ : ChevalleyGroups.LtImpl e.l} {R R' : Type} [CommRing R] [CommRing R'] {a : HasDerivAtCondition e.s.N m R} {b : HasDerivAtCondition e.s.N m' R'}
  {x x' x'' : R →+* e.w.V} {Y Y' : FlipCondition e.s.N e.w.V} {π s t : e.w.V} {I : Ideal e.w.V} {η : R' →+* R} {Γ : FlipCondition e.s.N R}
variable (v : IsRegularIsAdicCompleteCondition p e.w.V)
include v
variable (K : submoduleSubmonoidEnd p e.H e.μ Λ)
include K
variable (o : a.SubringLamCondition p e.H e.μ Λ)
include o
end PureShimura.PadicFrobenius.submoduleInProof_18
