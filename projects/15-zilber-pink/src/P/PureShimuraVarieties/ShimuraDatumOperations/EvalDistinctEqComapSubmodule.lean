import P.PureShimuraVarieties.ShimuraDatumOperations.ResidualByPow
import P.PureShimuraVarieties.ShimuraDatumOperations.MulIdentityAndCongrRight

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.AdelicGaloisAction.ShimuraDatumOperations
open Matrix Module PureShimura.L PureShimura.Dt
variable {D D' E : Dt} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {α : PrimrecConstCondition D'.n D.n ℚ} {U : CoeffConstantZeroCondition D.n}

theorem idealSpanIff_3 {G : CoeffConstantZeroCondition E.n} (g : submoduleCompletion e U α G) {x : MatrixMvPolynomialCondition D.n AdImpl} {x' : MatrixMvPolynomialCondition D'.n AdImpl} :
    degreeOfEqMinpoly e x x' ∈ mvPolynomialBound_2 G ↔ x ∈ mvPolynomialBound_2 U ∧ x' = idealSpan_2 α *ᵥ x := by
  have k : ∀ φ : AdImpl →ₗ[ℚ] ℚ, φ ∘ degreeOfEqMinpoly e x x' ∈ G ↔ φ ∘ x ∈ U ∧ φ ∘ x' = φ ∘ (idealSpan_2 α *ᵥ x) := fun φ => by
    rw [letIToAlgebraGt, g, idealSpanIdentity_7]
    exact ⟨fun ⟨_, a, b⟩ => by rw [(injectiveGt_5.1 b).1, (injectiveGt_5.1 b).2]; exact ⟨a, rfl⟩, fun ⟨a, b⟩ => ⟨_, a, by rw [b]⟩⟩
  exact ⟨fun h => ⟨fun φ => ((k φ).1 (h φ)).1, totalDegreeEqAeval_2 fun φ => ((k φ).1 (h φ)).2⟩, fun h φ => (k φ).2 ⟨h.1 φ, by rw [h.2]⟩⟩

theorem evalDistinctEqComapSubmodule (m0 : modelInProof_2) (addBound_2 : TorsionValuationSubringCondition) (hx : SubalgebraSubmoduleSubmodule) (canonicalHeights_4 : TypCondition) : PairSubalgebraCondition := by
  rintro D D' T T' σ U α y y' u y₁ famZMod_33 v ⟨E, e, P, h, i, co⟩ r m m'
  obtain ⟨g1, g2, continuousLinearMapInProof⟩ := canonicalHeights_4 D D' E e h
  obtain ⟨G, g⟩ := g1 U α
  obtain ⟨u', w, -⟩ := (m0 D T σ y y' u m).1
  obtain ⟨v', w', -⟩ := (m0 D' T' σ y₁ famZMod_33 v m').1
  have mp := (i σ _ _ fun N => fromBlocksIdentity e (u N) (v N)).2 ⟨y, y', u, y₁, famZMod_33, v, m, m', rfl, rfl, fun _ _ => expSym_3⟩
  obtain ⟨G', t, c, f, -, k⟩ := addBound_2 E P σ _ _ _ G co mp (((continuousLinearMapInProof U α G g).2.2 y y₁).2 r)
  rw [iffMulLeExacts (P.wf _ _ _ _ mp).2.2.2.1, surjectiveExactsGt] at c
  have c' := (pNeNatDegree_2 (g' := fromBlocksIdentity e (mvPolynomialIsHomogeneous_2 u') (mvPolynomialIsHomogeneous_2 v')) (by rw [eIdentity_5, w.i, w'.i, matrixEqOne_26]) c f.le).1
  obtain ⟨U', β, g'⟩ := g2 G' fun x a => by
    have := c' _ (matrixIff_10.2 a)
    rw [show matrixInProof_10 (degreeOfEqMinpoly e 0 x) = degreeOfEqMinpoly e (matrixInProof_10 0) (matrixInProof_10 x) from letIToAlgebraGt (algebraMap ℚ AdImpl), surjectiveMulVecEq, map_zero, mulVec_zero, idealSpanIff_3 g,
      mulVec_zero] at this
    exact matrixIdentity_52 (by rw [← w'.lieLeNorm (matrixInProof_10 x), this.2, mulVec_zero, map_zero])
  have s : ∀ z ∈ mvPolynomialBound_2 U, mvPolynomialIsHomogeneous_2 u *ᵥ z ∈ mvPolynomialBound_2 U' ∧ mvPolynomialIsHomogeneous_2 v *ᵥ idealSpan_2 α *ᵥ z = idealSpan_2 β *ᵥ mvPolynomialIsHomogeneous_2 u *ᵥ z := fun z a => by
    rw [← idealSpanIff_3 g', ← surjectiveMulVecEq]; exact c _ ((idealSpanIff_3 g).2 ⟨a, rfl⟩)
  refine ⟨U', β, ((continuousLinearMapInProof U' β G' g').2.2 _ _).1 t, (iffMulLeExacts w.c).2 fun z a => (s z a).1,
    (continuousLinearMapInProof U' β G' g').1.symm.trans (f.trans (continuousLinearMapInProof U α G g).1), (idealSpanIff_2 w.c w'.c).2 fun z a => (s z a).2, fun N p x a => ?_⟩
  obtain ⟨z₀, b₀, w₁, n, q₀⟩ := k (degreeOfEqMinpoly e x (y₁ + matrixInProof_4 α *ᵥ (x - y))) ⟨(h.2.1 _ _).2 ⟨a.1, hx D D' U α y y₁ r x a⟩, by
    rw [submoduleLePow, add_sub_cancel_left]; exact ((continuousLinearMapInProof U α G g).2.1 _ _).2 ⟨a.2, rfl⟩⟩
  obtain ⟨γ, l, o, q⟩ := q₀ N p
  obtain ⟨z, b, rfl⟩ := o.symm.subset b₀
  obtain ⟨x', x₁, rfl⟩ := uIdentity_2 e z
  have n' := ((m0 E P σ _ _ _ n).2.2.1 _ (inv_mem l)).1
  have q' := expSym_5 (expSym_3 (A := γ⁻¹.1)) q
  rw [← mul_assoc, γ.inv_mul, one_mul] at q'
  rw [← TorCondition.arithmeticActionIdentity, inv_mul_cancel, TorCondition.arithmeticActionEqEval] at n'
  have b' := b.2
  rw [submoduleLePow, (continuousLinearMapInProof U' β G' g').2.1] at b'
  refine ⟨x', ⟨((h.2.1 _ _).1 b.1).1, b'.1⟩, ?_⟩
  rw [← b'.2, add_sub_cancel]
  exact injectiveGtExpSym (w := fun N => fromBlocksIdentity e (u N) (v N)) i p expSym_3 ⟨_, n', q'⟩

end PureShimura.AdelicGaloisAction.ShimuraDatumOperations
