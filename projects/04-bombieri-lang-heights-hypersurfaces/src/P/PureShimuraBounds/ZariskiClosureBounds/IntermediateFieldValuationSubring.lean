import P.PureShimuraBounds.ZariskiClosureBounds.CommuteIdentityImp
import P.PureShimuraBounds.ZariskiClosureBounds.CutOutInWeight

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.subringInProof_34
open Polynomial
open scoped Classical
attribute [-instance] instDecidableEqProd

variable {K K' Γ Γ' : Type} [Field K] [Field K'] [IsAlgClosed K] [IsAlgClosed K'] [LinearOrderedCommGroupWithZero Γ]
  [LinearOrderedCommGroupWithZero Γ'] {v : Valuation K Γ} {v' : Valuation K' Γ'}
theorem sMemEval (oneLtValuation : ∃ ρ, 1 < v ρ) (hOneStrictBound_9 : ∃ ρ, 1 < v' ρ) : primePadicAlgCl_2.Core (v · ≤ v ·) (v' · ≤ v' ·) := fun d S fin h b => by
  lift S to Finset (K × K') using fin
  have l' := ackBound d
  have c := adjoinEqTop (S := S) (P := fun k x => x ∈ primePadicAlgCl_2.isAlgClosedIsLocalRing (k + 1) (S : Set (K × K'))) (fun _ => primePadicAlgCl_2.algebraMapIdentity) ⟨primePadicAlgCl_2.coeffEqF, primePadicAlgCl_2.coeffEqConstantCoeff, primePadicAlgCl_2.existsCharZeroIsAlgClosed primePadicAlgCl_2.coeffEqConstantCoeff⟩
    fun _ _ _ p q => ⟨primePadicAlgCl_2.add p q, primePadicAlgCl_2.mul p q⟩
  obtain ⟨b', g⟩ := coeffEqSign oneLtValuation hOneStrictBound_9 (S := S) (d := d + 1 + (d + 1)) (fun x p y q => h x (primePadicAlgCl_2.up (c _ x p) l') y (primePadicAlgCl_2.up (c _ y q) l')) b
  have e : ∀ f ∈ primePadicAlgCl_2.AddSubmonoidSubmoduleCarrier d (primePadicAlgCl_2.isAlgClosedIsLocalRing 0 (S : Set (K × K'))), f.eval (b, b') ∈ T (insert (b, b') S) (d + 1 + (d + 1)) := fun f p => by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le p.1)]
    refine mono (mprInProof fun i m => mul (k := d) ?_ (mono (pow (k := 0) (algebraMapIdentity (Finset.mem_insert_self _ _)) i)
      (by have := Finset.mem_range.1 m; omega))) (by rw [Finset.card_range])
    rcases p.2 i with e | e | e
    exacts [e ▸ aevalIff, e ▸ ackMembership, algebraMapIdentity (Finset.mem_insert_of_mem e)]
  exact ⟨b', by rintro _ ⟨f, p, rfl⟩ _ ⟨f', q, rfl⟩; exact g _ (e f p) _ (e f' q)⟩
omit [IsAlgClosed K] in
theorem pderivGt : primePadicAlgCl_2.subalgebraInProof_9 (v · ≤ v ·) := ⟨by simp, fun x y z o => by simp [mul_le_mul_iff_left₀ (pow_pos (v.pos_iff.2 o) 2)]⟩
omit [IsAlgClosed K] in
theorem oneLtValuation {O : ValuationSubring K} (h : O ≠ ⊤) : ∃ ρ, 1 < O.valuation ρ := by_contra fun q =>
  h (eq_top_iff.2 fun x _ => (O.valuation_le_one_iff x).1 (not_lt.1 fun l => q ⟨x, l⟩))
theorem intermediateFieldValuationSubring : PureShimuraBounds.K.SubringAddSubmonoidCondition_2 := primePadicAlgCl_2.commuteIdentityImp (T := intermediateFieldInProof_21) (fun w : {O : ValuationSubring ℂ // O ≠ ⊤} => pderivGt (v := w.1.valuation))
  fun w w' : {O : ValuationSubring ℂ // O ≠ ⊤} => sMemEval (oneLtValuation w.2) (oneLtValuation w'.2)

end PureShimuraBounds.subringInProof_34
