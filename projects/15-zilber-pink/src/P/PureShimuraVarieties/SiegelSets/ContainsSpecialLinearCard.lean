import P.PureShimuraVarieties.SiegelSets.SeminormedAddGroupFrequently
import P.PureShimuraVarieties.SiegelSets.UpMax
import P.PureShimuraVarieties.SiegelSets.Matrix

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.SiegelSetBounds
open PureShimura K

theorem elimCardIdentity_3 {D : Dt} {R : ℕ} (hs : mvPowerSeries_3 D R) :
    elimCard (A 99 R) fun z : MatrixMvPolynomialCondition D.n ℝ => z ∈ pts D.L ∧ N.polynomialMvPolynomial D z = N.polynomialMvPolynomial D D.y₀ := by
  have := ForAllDataInProof.intermediateFieldSubalgebraGt.sAImpl hs.1
  have : Dd (sAImpl hs.1) D 0 := ⟨hs⟩
  exact mvPolynomialValuationSubring (sAImpl hs.1) 99

theorem containsSpecialLinearCard {F : ℕ → ℕ} (g : submoduleCompletion F) : NumberFieldDifferentiableOnCondition (casesZero F) := fun D R b hs l => by
  have B : ContainsSpecialLinearImpl (A 99 R) := (sAImpl hs.1).factorialBoundIdentity 99
  have c : contDiffAtEqFderiv ℝ (MatrixMvPolynomialCondition D.n ℝ) ≤ A 99 R := by
    show Fintype.card (Fin D.n × Unit) ≤ _
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, mul_one]
    exact hs.2.1.1.trans (Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) 99 R)
  obtain ⟨-, w⟩ := ncardBound B c (elimCardIdentity_3 hs) (x := D.y₀) ⟨D.mem, rfl⟩
  have fin : {z ∈ pts D.L | N.polynomialMvPolynomial D z = N.polynomialMvPolynomial D D.y₀}.Finite := PureShimura.R.existsRangeAtTop D.mem
  have k := (w fin.countable).2
  have e : A 5 (A 99 R) = A 104 R := by unfold A; rw [← Function.iterate_add_apply]
  rw [e] at k
  exact k.trans ((K.powBoundInProof_5 g (n := 12) (by norm_num) R).trans ((J.ackBound_7 g (by norm_num) R).trans l))

end PureShimuraBounds.SiegelSetBounds
