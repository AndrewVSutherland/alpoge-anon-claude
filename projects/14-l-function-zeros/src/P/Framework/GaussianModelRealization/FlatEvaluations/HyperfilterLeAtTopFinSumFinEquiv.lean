module

public import P.Framework.GaussianModelRealization.FlatEvaluations.MatrixGeneralLinearGroup
public import P.Framework.GaussianModelRealization.FlatEvaluations.TendstoBound
import P.Framework.GaussianModelRealization.FlatEvaluations.StatementEqProofType
import P.Framework.GaussianModelRealization.FlatEvaluations.HrWithLp

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open CastSuccLtLastIntegrableOnConstTheory

variable {F : Flat} {r : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} (h : TagMatrixCondition_4 F r)
include h

theorem TagMatrixCondition_4.differentialEqAevalAeval (I : Finset BinaryIndex) (x : Bool → PartitionPath BinaryIndex) (hx : ∀ j, (x j).IsNonnegativeFiltration)
    (hc : PartitionPath.OnCommonChain I (x false) (x true)) :
    EuclideanSpaceInnerCondition r (fun j => aevalIffEvalIff (x j)) (fun j => aevalIffEvalIff (x j))
      fun j j' => PartitionPath.entropyProfilePairing I (x j) (x j') := by
  have hP : ∀ j, TagCondition I (x j) := fun j => ⟨hx j, by cases j; exacts [hc.1, hc.2.1]⟩
  obtain ⟨c, mvPolynomialInProof_1018, ξ₁, h₀, h₁⟩ := existsMatrixRange (hP false) (hP true) hc
  let ξ : Bool → Fin c.q → ℝ := fun j => bif j then ξ₁ else mvPolynomialInProof_1018
  have hL : ∀ j, c.PrimesPminLogPminData (x j) (ξ j) := fun j => by cases j; exacts [h₀, h₁]
  obtain ⟨n, hR, hn⟩ := tendstoGtLog_7 c
  refine hrWithLp F n c.e c.valuePos hn ξ (fun j => (hL j).nonneg)
    (fun j j' => ((hL j).valuationBound_16 (hL j') (hP j) (hP j')).symm) fun b a m => ?_
  refine (h I _ _ m (fun _ => (hP _).aevalIffEvalIff _) fun _ => (hP _).aevalIffEvalIff _).congr' ?_
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop #I)] with j hj
  obtain ⟨R⟩ := hR j hj
  have hS : ∀ (p : Bool × ℝ≥0 × ℝ) s, ReadCondition ((cMFieldProperties_2 I j (aevalIffEvalIff (x p.1) p.2.1)).up s)
      (((hend (n j) j ((p.2.1 : ℝ) • ξ p.1)).up s).comapSubmodule R.e) :=
    fun p => (R.statement_eq_proof_type ((hL p.1).aevalIffEvalIff p.2.1.2) ((hP p.1).aevalIffEvalIff _).1.1).up
  exact (adjoinIdentityIdentity_4 F one_pos (fun k => hS (b k) _) (fun i => hS (a i) _) m).trans
    (comapSubmoduleIdentity_15 F R.e 1 1 _ _ m)

theorem TagMatrixCondition_4.add (I I' : Finset BinaryIndex) (x x' : PartitionPath BinaryIndex) (hx : TagCondition I x) (hx' : TagCondition I' x')
    (hd : Disjoint I I') :
    EuclideanSpaceInnerCondition r (fun j => aevalIffEvalIff (![x, x', x.add x'] j)) (fun j => aevalIffEvalIff (![x, x', x.add x'] j))
      !![PartitionPath.entropyProfilePairing I x x, 0, PartitionPath.entropyProfilePairing I x x;
        0, PartitionPath.entropyProfilePairing I' x' x', PartitionPath.entropyProfilePairing I' x' x';
        PartitionPath.entropyProfilePairing I x x, PartitionPath.entropyProfilePairing I' x' x',
        PartitionPath.entropyProfilePairing I x x + PartitionPath.entropyProfilePairing I' x' x'] := by
  obtain ⟨c, ξ, -, hξ, -⟩ := existsMatrixRange hx hx hx.valueNonnegMatrix
  obtain ⟨c', finiteIndexInProof, -, hAevalIffEval, -⟩ := existsMatrixRange hx' hx' hx'.valueNonnegMatrix
  obtain ⟨n, hR, hn⟩ := tendstoGtLog_7 c
  obtain ⟨n', hR', hn'⟩ := tendstoGtLog_7 c'
  let α : Fin 3 → ℝ := ![1, 0, 1]
  let α' : Fin 3 → ℝ := ![0, 1, 1]
  have hα : ∀ t, 0 ≤ α t ∧ 0 ≤ α' t := by intro t; fin_cases t <;> simp [α, α']
  have hz : ∀ z, aevalIffEvalIff z 0 = PartitionPath.zero := fun _ => ite_eq_left le_rfl
  have logInProof_154 : ∀ t y, aevalIffEvalIff (![x, x', x.add x'] t) y =
      (aevalIffEvalIff x (y * α t)).add (aevalIffEvalIff x' (y * α' t)) := by
    intro t y; fin_cases t <;> simp [α, α', hz, aevalIffEqX, unfoldEvalIffEq]
  refine hrWithLp F (fun j => linearIndependentIdentity (n j) (n' j)) (linearIndependentIdentity c.e c'.e) (fun i => ?_)
    (fun i => ?_) (fun t => linearIndependentIdentity (α t • ξ) (α' t • finiteIndexInProof)) (fun t i => ?_) (fun t t' => ?_)
    fun b a m => ?_
  any_goals obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;>
    simp only [finSumFinEquivEqElim, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
  · exact c.valuePos p
  · exact c'.valuePos p
  · exact hn p
  · exact hn' p
  · exact mul_nonneg (hα t).1 (hξ.nonneg p)
  · exact mul_nonneg (hα t).2 (hAevalIffEval.nonneg p)
  · rw [sumEqFinSumFinEquiv, hξ.valuationBound_16 hξ hx hx, hAevalIffEval.valuationBound_16 hAevalIffEval hx' hx']
    simp only [finSumFinEquivEqElim, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
    fin_cases t <;> fin_cases t' <;> simp [α, α']
  simp only [logInProof_154]
  refine tendstoInProof_4 (h (I ∪ I') _ _ m (fun _ => (hx.aevalIffEvalIff _).add (hx'.aevalIffEvalIff _))
    fun _ => (hx.aevalIffEvalIff _).add (hx'.aevalIffEvalIff _)) fun η hη => ?_
  filter_upwards [Nat.hyperfilter_le_atTop (atTopInProof_2 F hd
    (fun k => ⟨(aevalIffEvalIff x ((b k).2.1 * α (b k).1), aevalIffEvalIff x' ((b k).2.1 * α' (b k).1)), (b k).2.2⟩)
    (fun i => ⟨(aevalIffEvalIff x ((a i).2.1 * α (a i).1), aevalIffEvalIff x' ((a i).2.1 * α' (a i).1)), (a i).2.2⟩) m
    (fun _ => ⟨hx.aevalIffEvalIff _, hx'.aevalIffEvalIff _⟩) (fun _ => ⟨hx.aevalIffEvalIff _, hx'.aevalIffEvalIff _⟩) hη),
    Nat.hyperfilter_le_atTop (eventually_ge_atTop (#I + #I'))] with j hj hj'
  obtain ⟨R⟩ := hR j (by omega)
  obtain ⟨R'⟩ := hR' j (by omega)
  have hS : ∀ (p : Fin 3 × ℝ≥0 × ℝ) s, ∃ e, ReadCondition (((cMFieldProperties_2 I j (aevalIffEvalIff x (p.2.1 * α p.1))).mul
      (cMFieldProperties_2 I' j (aevalIffEvalIff x' (p.2.1 * α' p.1)))).up s) e ∧ ReadCondition e (((hend (linearIndependentIdentity (n j) (n' j)) j
      ((p.2.1 : ℝ) • linearIndependentIdentity (α p.1 • ξ) (α' p.1 • finiteIndexInProof))).up s).comapSubmodule
      ((R.e.prodCongr R'.e).trans (equivSumPiEquivProdPi (n j) (n' j)))) := fun p s => by
    rw [finSumFinEquivSurjectiveEq, smul_smul, smul_smul]
    obtain ⟨e, h₁, h₂⟩ := R.existsComapSubmoduleProdCongr R' (hξ.aevalIffEvalIff (mul_nonneg p.2.1.2 (hα p.1).1))
      (hAevalIffEval.aevalIffEvalIff (mul_nonneg p.2.1.2 (hα p.1).2)) (hx.aevalIffEvalIff _).1.1 (hx'.aevalIffEvalIff _).1.1
    exact ⟨e.up s, h₁.up s, h₂.up s⟩
  choose E hE hEImpl using hS
  have hQ := (adjoinIdentityIdentity_4 F one_pos (fun k => hE (b k) (-(b k).2.2))
    (fun i => hE (a i) (a i).2.2) m).trans
    ((adjoinIdentityIdentity_4 F one_pos (fun k => hEImpl (b k) _) (fun i => hEImpl (a i) _) m).trans
      (comapSubmoduleIdentity_15 F _ 1 1 _ _ m))
  exact ⟨hj.1.trans_eq (congrArg (η * ·) hQ), hQ.symm.trans_le hj.2⟩

end ArithmeticProofFramework.FlatRealization
