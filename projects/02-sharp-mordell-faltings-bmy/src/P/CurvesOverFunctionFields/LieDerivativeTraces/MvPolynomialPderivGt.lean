import P.CurvesOverFunctionFields.LieDerivativeTraces.ArithmeticConditionCondition
import P.CurvesOverFunctionFields.AutomorphismAge.EtaleCoordinatesRing

namespace Arithmetic.FunctionFieldCurves.LieDerivativeTraces

open scoped Classical

theorem mvPolynomialPderivGt : DerivationConditionRedCondition_2 := by
  intro mapMulMulNeZeroEq mvPolynomialInProof_9 pderivGt ratFuncEqTop ilImpl matrixInProof normLeC rtImpl L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB d D₀ ρ hd hf hρ
  obtain ⟨-, uniq, alg, -, -, -, -, -, -, mk⟩ := pderivGt L Ω F t ht hg X b S M hM
  obtain ⟨D, hD, hdis⟩ := mk D₀
  obtain ⟨a, N, ha⟩ := ilImpl L Ω F t ht hg X b S M hM d D hd hD
  obtain ⟨hp, -, hn⟩ := ratFuncEqTop L Ω F t ht hg X b S M hM d a D N ha hf
  obtain ⟨σ, hσ⟩ := mvPolynomialInProof_9 L _ S _ M.sp D _ N hD hp
  obtain ⟨i⟩ := S.pos
  obtain ⟨x, hx, -⟩ := hD.2.2 i
  refine ⟨a, D, N, 2 * σ, ha.lift, ⟨x, hx⟩, hdis, ha.rangeMemNonunits, fun n hn2 r q hq hon => ?_⟩
  have ex : ∀ x, ∃ e : ℕ → F, x ∈ D → ValuationSubringSubfieldDerivation X n x (cenImpl M x) e ∧ (∀ j i, M.mvPolynomialEqEval_2 X n i (e j) ≤ 1) ∧
      SingleFinsuppCondition S n (M.sp x) (redPar M) fun j => M.ratFuncEqTop X n (e j) := fun x => by
    by_cases hx : x ∈ D
    · obtain ⟨e, he⟩ := matrixInProof L Ω F t ht hg X b S M hM hB n hn2 x (hD.2.1 x hx)
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose e he using ex
  obtain ⟨τ, hτ⟩ := (mapMulMulNeZeroEq Ω F X n).2 d a D _ N e r q ha.lift ha.rangeMemNonunits (fun x hx => (he x hx).1) hq
  obtain ⟨l, hl, hs⟩ := rtImpl L Ω F t ht hg X b S M hM d a D N ha hf n (by omega) e r q τ
    (fun j => hq ▸ Submodule.subset_span ⟨j, rfl⟩) hon (fun x hx => ⟨(he x hx).1, (he x hx).2.1⟩) hτ
  have h2 := hσ n (by omega) _ r _ l (normLeC L Ω F t ht hg X b S M hM hB n hn2 r q hq hon)
    (fun x hx => (he x hx).2.2) hs
  refine ⟨τ, ⟨e, fun x hx => (he x hx).1, hτ⟩, ?_⟩
  have h3 : ∑ β ∈ S.rangeBound, ρ β = 2 * ∑ β ∈ S.rangeBound, hkjInProof S (redInProof_2 M a) (redPar M) β := by
    have : ∑ β ∈ S.rangeBound, hkjInProof S (redInProof_2 M a) (redPar M) (S.topInProof β) = ∑ β ∈ S.rangeBound, hkjInProof S (redInProof_2 M a) (redPar M) β := by
      have mem : ∀ β ∈ S.rangeBound, S.topInProof β ∈ S.rangeBound := fun β hβ => by
        simp only [FintFieldAlgRedData.rangeBound, Set.Finite.mem_toFinset, Set.mem_setOf_eq, S.hTopIdentity] at hβ ⊢
        exact hβ.symm
      exact Finset.sum_nbij' S.topInProof S.topInProof mem mem (fun β _ => S.hTopIdentity β) (fun β _ => S.hTopIdentity β) fun _ _ => rfl
    rw [two_mul]
    nth_rewrite 2 [← this]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β hβ => ?_
    obtain ⟨c, hc, hc'⟩ := hρ β hβ
    exact uniq _ _ _ hc' (hn β hβ c hc)
  have h4 := (alg _ _ _ _ (alg _ _ _ _ hl hl).1 (alg _ _ _ _ hl hl).1).1
  convert h4 using 1
  · ring
  · rw [h3]
    linear_combination -2 * h2

end Arithmetic.FunctionFieldCurves.LieDerivativeTraces
