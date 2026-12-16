import P.CurvesOverFunctionFields.LieDerivativeTraces.Approx

noncomputable section

namespace Arithmetic.FunctionFieldCurves.LieDerivativeTraces

open Module
open scoped Classical

namespace SelfLeToNatApproxTheory

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

theorem symbol (hL : CardInjectiveSupportMonomialPrimes) (hC : PlaceValuationIdentityCondition_4) (hA : DerivationValuationIdentityCondition) (hO : DerivationPlaceCondition) (X : Frame k F) (n : ℤ)
    (z : PlaceImpl k F → F) (hz : ∀ P : PlaceImpl k F, P.valuationIdentity (z P) = 1) (Y : EvenAevalIdentityValuationData k F (PlaceImpl k F))
    (hc : ∀ P i q, Y.c P i q = prodGt X n (z P) P i q) (ht : ∀ P i, Y.t P i = z P ^ i * X.D (z P) ^ n)
    (f : F) : ∃ T : End k F, (∀ q, T q = lieSub X n (valuationIdentity_11 X f) q) ∧
      Y.PermEquivPermData n T fun P i => P.aevalEqZero_4 (z P) i (f * X.D (z P)) := by
  obtain ⟨hlift, isLeftInProof_7⟩ := (hA k F X).2.1 f
  obtain ⟨-, hP⟩ := hO k F X 0 (valuationIdentity_11 X f) hlift
  have hG : ∀ P i g, Y.G P i g ↔ P.oneLeFinrank (i - n * X.K P) g := fun P i g => by
    simp only [EvenAevalIdentityValuationData.G, hc]
    exact prodGtIffMul hC X n (hz P) i g
  have hα : ∀ P i, P.aevalEqZero_4 (z P) i (f * X.D (z P)) = prodGt X (-1) (z P) P i f := fun P i => by
    simp only [prodGt, zpow_neg_one, div_inv_eq_mul]
  have hB := heightOneSpectrumDistinct_4 hL hC X z hz (-1) f
  simp only [zpow_neg_one, div_inv_eq_mul, ← isLeftInProof_7] at hB
  set N := 1 + ∑ P ∈ hB.toFinset, (-(P.valuationIdentity (valuationIdentity_11 X f (z P)))).toNat with hXIdentity_2
  have hN : ∀ P : PlaceImpl k F, P.oneLeFinrank (1 - N) (valuationIdentity_11 X f (z P)) := fun P => by
    by_cases h : P.oneLeFinrank 0 (valuationIdentity_11 X f (z P))
    · exact h.imp_right fun h' => le_trans (by omega) h'
    · have h1 : (-(P.valuationIdentity (valuationIdentity_11 X f (z P)))).toNat ≤ ∑ P ∈ hB.toFinset, (-(P.valuationIdentity (valuationIdentity_11 X f (z P)))).toNat :=
        Finset.single_le_sum (f := fun P => (-(P.valuationIdentity (valuationIdentity_11 X f (z P)))).toNat) (fun _ _ => Nat.zero_le _)
          (hB.mem_toFinset.2 h)
      have h2 := Int.self_le_toNat (-(P.valuationIdentity (valuationIdentity_11 X f (z P))))
      right
      omega
  let T : End k F :=
    { toFun := lieSub X n (valuationIdentity_11 X f)
      map_add' := fun a b => by simp only [lieSub, map_add]; ring
      map_smul' := fun c a => by
        simp only [lieSub, isLeftInProof_7, RingHom.id_apply, Algebra.smul_def]
        simp only [Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul, mul_zero, add_zero]
        ring }
  refine ⟨T, fun q => rfl, ⟨⟨hB.toFinset, N, fun P i g hg => ?_, fun P hdInProof g hg => ?_⟩, fun P j l => ?_, ?_⟩⟩
  · obtain ⟨h2, -⟩ := hP P (z P) (hz P)
    rw [hG] at hg ⊢
    rw [show i - (N : ℤ) - n * X.K P = i - n * X.K P - N by ring]
    exact (h2 N (hN P) _ g hg).2 n
  · obtain ⟨-, h3, -⟩ := hP P (z P) (hz P)
    have hgeImpl : P.oneLeFinrank 0 (valuationIdentity_11 X f (z P)) := by simpa using hdInProof
    rw [hG, zero_sub] at hg ⊢
    exact (h3 hgeImpl g).2 n hg
  · obtain ⟨-, -, -, h5⟩ := hP P (z P) (hz P)
    simp only [EvenAevalIdentityValuationData.m, hc, ht]
    show prodGt X n (z P) P j (lieSub X n (valuationIdentity_11 X f) _) = _
    rw [h5, isLeftInProof_7]
  · simpa only [hα] using supportGtProdGt hL hC X z hz (-1) f

end SelfLeToNatApproxTheory

theorem placeFin : EndConditionCondition_8 := by
  intro hL hC hA hO k F _ _ _ _ X n z hz
  let Y : EvenAevalIdentityValuationData k F (PlaceImpl k F) :=
    { c := fun P i => SelfLeToNatApproxTheory.toFunProdGt hC X n (hz P) i
      t := fun P i => z P ^ i * X.D (z P) ^ n
      fin := fun q => SelfLeToNatApproxTheory.supportGtProdGt hL hC X z hz n q
      dual := fun P i j => SelfLeToNatApproxTheory.prodGtIdentity_3 hC X n (hz P) i j }
  have hG : ∀ P i q, Y.G P i q ↔ P.oneLeFinrank (i - n * X.K P) q := fun P i q =>
    SelfLeToNatApproxTheory.prodGtIffMul hC X n (hz P) i q
  refine ⟨Y, fun _ _ _ => rfl, hG, fun Q v => ?_,
    SelfLeToNatApproxTheory.symbol hL hC hA hO X n z hz Y (fun _ _ _ => rfl) (fun _ _ => rfl)⟩
  obtain ⟨q, hq⟩ := SelfLeToNatApproxTheory.approx hL hC X n z hz Q v
  exact ⟨q, fun y hy => by rw [EvenAevalIdentityValuationData.valuationSubringIdentity]; exact hq y hy⟩

end Arithmetic.FunctionFieldCurves.LieDerivativeTraces
