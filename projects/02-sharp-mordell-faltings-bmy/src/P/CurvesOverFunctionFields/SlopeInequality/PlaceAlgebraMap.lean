import P.CurvesOverFunctionFields.SlopeInequality.Inter
import P.CurvesOverFunctionFields.SlopeInequality.AddMonoidHomMk

namespace Arithmetic.FunctionFieldCurves.SlopeInequality

open Module TensorProduct
open scoped NNReal Classical

theorem placeAlgebraMap_3 : ArithmeticValuationCondition_21 := by
  intro hC hD hLamMembership hK hCastSuccIdentity k F _ _ _ _ X hg Q Δ hΔ
  have mvPolynomialCastRingHom_6 : ∀ P' : PlaceImpl Q.Φ Q.G, ∀ a a' A, Q.KeepCondition a a' A →
      A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x)) =
        Q.j (a X.x) - algebraMap Q.Φ Q.G (a' (P'.val (Q.j X.x))) := by
    intro P' a a' A hB
    rw [map_sub, hB.1, Q.frame.1, hB.2.2]
  have keep : ∀ P' : PlaceImpl Q.Φ Q.G, Q.AlgebraMapCondition_6 P' → ∀ a a' A, Q.KeepCondition a a' A →
      P'.oneLeFinrank 1 (A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x))) → ∀ n g, P'.oneLeFinrank n g → P'.oneLeFinrank n (A g) := by
    intro P' hm a a' A hB h1 n g hg'
    have hz := ((hK k F X hg Q).2 P' hm).2.1
    have := ((hD Q.Φ Q.G Q.Y P' _ hz).1 a' A hB.1).1 1 le_rfl h1 n g hg'
    simpa using this
  refine ⟨fun a a' A hB n f hf => keep Δ hΔ.1 a a' A hB ?_ n f hf, ?_⟩
  · rw [mvPolynomialCastRingHom_6 Δ a a' A hB, hΔ.2, hB.2.1, ← hΔ.2]
    exact Δ.algebraMapInProof_8 hC.ratFunc_2 (hΔ.1 _)
  · intro P' hm hNeInProof
    obtain ⟨-, hz, -, θ, hθ⟩ := (hK k F X hg Q).2 P' hm
    have hIsIntegralEqPolynomial_2 : Q.i ≠ θ := by
      intro h
      apply hNeInProof
      have hP : Q.ZModRangeCondition P' := ⟨hm, fun f => by rw [← hθ f, ← h]⟩
      exact (hCastSuccIdentity k F X hg Q).unique hP hΔ
    obtain ⟨y, hy⟩ := hLamMembership k F X Q.Φ Q.i θ Q.isAlgebraicAdjoin hIsIntegralEqPolynomial_2
    refine ⟨y, fun d a a' A hS hB f hf => ?_⟩
    have hn1 : ¬ P'.oneLeFinrank 1 (A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x))) := by
      intro h1
      apply hy d a a' hS hB.2.1
      intro f
      have hk := keep P' hm a a' A hB h1 1 _ (P'.algebraMapInProof_8 hC.ratFunc_2 (hm f))
      rw [map_sub, hB.1, hB.2.2] at hk
      have h2 := P'.algebraMapInProof_8 hC.ratFunc_2 (hm (a f))
      have h3 := P'.subEqAddNeg hC.unfoldVAdd hC.addValuationWithTop h2 hk
      have e : Q.j (a f) - algebraMap Q.Φ Q.G (P'.val (Q.j (a f))) -
          (Q.j (a f) - algebraMap Q.Φ Q.G (a' (P'.val (Q.j f)))) =
          algebraMap Q.Φ Q.G (a' (P'.val (Q.j f)) - P'.val (Q.j (a f))) := by
        rw [map_sub]; ring
      rw [e] at h3
      have := P'.cEqZero_2 hC.ratFunc h3
      rw [hθ, hθ]
      exact sub_eq_zero.1 this
    have hAlgebraMapEqBy_33 : P'.oneLeFinrank 0 (A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x))) := by
      rw [mvPolynomialCastRingHom_6 P' a a' A hB]
      simpa using P'.subEqAddNeg hC.unfoldVAdd hC.addValuationWithTop (hm _) (P'.algebraMapInProof_4 hC.ratFunc _)
    have hne0 : A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x)) ≠ 0 := fun h => hn1 (Or.inl h)
    have hordImpl : P'.valuationIdentity (A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x))) = 0 := by
      have h0 := (P'.valuationIdentityIff hne0).1 hAlgebraMapEqBy_33
      have h1 : ¬ 1 ≤ P'.valuationIdentity (A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x))) := fun h => hn1 (Or.inr h)
      omega
    exact ((hD Q.Φ Q.G Q.Y P' _ hz).1 a' A hB.1).2.2 hne0 hordImpl f hf

end Arithmetic.FunctionFieldCurves.SlopeInequality
