module
public import P.ThetaNullHeights.SymmetricForms.Forms
public import P.ThetaNullHeights.PDerivationLifts.EvalRed

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight
open PDerivationLifts Matrix

public theorem nontrivialMvPolynomial : PrimeCharPCondition_94 := by
  intro p _ k E T T' _ _ _ _ _ _ _ 𝒮 M M' φ η η' u v s P₀ P δ' formsInProof_11 hcol hc hη hLe_2 valuationAlgebraMap_7 l f e
  obtain ⟨δ, frameDim, ϖ, hδ, hϖ, hP⟩ := hcol
  have : Nontrivial T := φ.mvPolynomialInProof_36.domain_nontrivial
  have : CharP T p := charP_of_injective_algebraMap' k p
  have : CharP T' p := charP_of_injective_algebraMap' k p
  have : CharP M'.Total p := charP_of_injective_algebraMap M'.subgroupGtArithmeticAction.injective p
  set W := algebraMap 𝒮.Base M.carrierInProof_5 (𝒮.jacobian f) with hW
  set x : 𝒮.Coord → M.carrierInProof_5 := fun i => algebraMap 𝒮.Base M.carrierInProof_5 (𝒮.frame f i) with hx
  set w := φ.mvPolynomialInProof_36 (M.subgroupGtArithmeticAction.base W) ^ p with hw
  have hdec : ∀ b, w * δ' b = φ.mvPolynomialInProof_36 ((M.partDerivative f).partInProof_2 p M.subgroupGtArithmeticAction.base δ b) +
      ∑ i, δ' (x i) * φ.mvPolynomialInProof_36 ((M.partDerivative f).partInProof p M.subgroupGtArithmeticAction.base i b) := fun b => by
    simpa using (outPrime_11 p M.carrierInProof_5 T 𝒮.Coord x W (M.partDerivative f) M.subgroupGtArithmeticAction.base δ hδ).2.2.2.2 T'
      φ.mvPolynomialInProof_36 1 δ' hLe_2 b
  have hT := injectiveIdentity_2 p 𝒮.dim 𝒮.order 𝒮.maxMaxCandidateOrder 𝒮.EtaleCoordinates M.carrierInProof_5 M.Lift T M.Total M'.carrierInProof_5 M'.Lift T'
    M'.Total (Option 𝒮.Coord) M.subgroupGtArithmeticAction M'.subgroupGtArithmeticAction φ (fun i => i.elim (M.subgroupGtArithmeticAction.base W ^ p) fun _ => 0)
    (fun i => i.elim ((M.partDerivative f).partInProof_2 p M.subgroupGtArithmeticAction.base δ) ((M.partDerivative f).partInProof p M.subgroupGtArithmeticAction.base))
    (fun i => i.elim (frameDim f) (ϖ f)) 1 δ' formsInProof_11 (fun i => i.elim 1 fun j => δ' (x j)) w
    (fun i => by cases i; exacts [(hϖ f).1, (hϖ f).2 _]) valuationAlgebraMap_7 (by simp [Fintype.sum_option, hw])
    (fun b => by simp [Fintype.sum_option, hdec b])
  choose z hz using hT
  have key : ∀ a, evalEqUniv M' l (φ.push (frameDim f a)) + ∑ i, δ' (x i) * evalEqUniv M' l (φ.push (ϖ f i a)) =
      w * ∑ c, φ.matrix c a ^ p * evalEqUniv M' l (formsInProof_11 c) := by
    intro a
    have h := congrArg (formsInProof_6 M' l) (hz a)
    simp only [map_add, map_sum, map_smul, formsIdentity_5, valueEqZero_316, smul_eq_mul,
      Fintype.sum_option, Option.elim, one_mul, add_zero] at h
    exact h.symm
  have hcoord : M.subgroupGtArithmeticAction.base W = M.coord (𝒮.red (𝒮.jacobian f)) := M.hBaseEqCoord _
  have mulLeAdd : ∀ c, ∑ a, φ.matrix c a * φ.mvPolynomialInProof_36 (M.subgroupGtArithmeticAction.base (η e a)) = s * M'.subgroupGtArithmeticAction.base (η' e c) :=
    fun c => congrFun (hη e) c
  set C := u ^ 𝒮.rank * v ^ (𝒮.rank + 1)
  calc φ.mvPolynomialInProof_36 (P₀ l f e) + ∑ i, φ.mvPolynomialInProof_36 (P l f e i) * δ' (x i)
      = ∑ a, C * φ.mvPolynomialInProof_36 (M.subgroupGtArithmeticAction.base (η e a)) ^ p *
          (evalEqUniv M' l (φ.push (frameDim f a)) + ∑ i, δ' (x i) * evalEqUniv M' l (φ.push (ϖ f i a))) := by
        simp only [(hP l f e).1, (hP l f e).2, baseInProof_6, map_sum, map_mul, map_pow, rankIdentity_5 M hc,
          Finset.sum_mul, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
        rw [Finset.sum_comm (s := Finset.univ (α := 𝒮.Coord))]
        congr 1
        · exact Finset.sum_congr rfl fun _ _ => by ring
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = C * w * ∑ c, (∑ a, φ.matrix c a * φ.mvPolynomialInProof_36 (M.subgroupGtArithmeticAction.base (η e a))) ^ p * evalEqUniv M' l (formsInProof_11 c) := by
        simp only [key, sum_pow_char, mul_pow, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        simp only [mulLeAdd, mul_pow, baseInProof_6, Finset.mul_sum, hw, hcoord]
        exact Finset.sum_congr rfl fun _ _ => by ring

end Arithmetic.AbelianHeights.ThetaNullHeight
