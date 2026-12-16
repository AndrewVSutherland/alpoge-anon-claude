import P.TranscendenceValuations.TranscendenceBasisValuations.SMemEval
import P.TranscendenceValuations.TranscendenceBasisValuations.GetMulLeMul

set_option autoImplicit false
noncomputable section
namespace submoduleInProof_65.CeilDivOneCeilDivZeroTheory
open IntermediateField ValuationHeightToolkit UniformBounds GT Set UniformBoundedness.ReductionModP.J
open Fintype (card)

theorem linearIndependentEqInl (submoduleInProof_693 : submoduleInProof_65.DerivationAckMembershipCondition_2) (submoduleInProof_192 : submoduleInProof_65.SubalgebraAckMembershipCondition) (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (valuationIff : UniformBounds.RelativeInequalityAtValuation) (uniformBounds : UniformBounds.UpdateSubringCondition) : submoduleInProof_65.MatrixSubmoduleCondition_2 := by
  intro Ω R _ _ _ _ ι _ J x hx logLeNatAbs _ _ _ q t n y D _ tb co _
  refine ⟨fun I I' L L' _ _ _ _ _ e' e α O _ => ?_, ?_, submoduleInProof_693 Ω R ι J x hx logLeNatAbs n y D co, fun m m0 r g hg => ?_⟩
  · refine congrArg (fun P : Prop => @ite ℕ P (Classical.propDecidable P) 1 0) (propext ⟨fun h i => ?_, fun h i => ?_⟩)
    · obtain ⟨i, rfl⟩ := e.surjective i
      exact (comapIffValuation_22 (α : L →+* L') O J (e' (e i) ∘ x)).2 (h i)
    · exact (comapIffValuation_22 (α : L →+* L') O J (e' (e i) ∘ x)).1 (h (e i))
  · obtain ⟨j, hj, x0⟩ := hx
    refine ⟨_, (fun i => x i / x j) ∘ (Fintype.equivFin ι).symm, fun O _ h => ?_⟩
    have o : subalgebraMvPolynomial J O.valuation x := ⟨j, hj, fun i => (valuationIffComap O x0).2 (by simpa using h (Fintype.equivFin ι i))⟩
    exact if_pos fun _ => o
  choose U T h using fun i => submoduleInProof_192 Ω R n y D co ι J x hx m m0 (g i) (hg i).1 (hg i).2
  obtain ⟨l, b, -, hb⟩ := ((finite_range t).union (finite_iUnion fun i => (T i).finite_toSet)).fin_param
  refine ⟨l, b, fun I _ _ => ⟨card I + card (Fin q) * m + m, fun L _ _ _ _ e _ K D' isHomogeneousIdentity O o π p => ?_⟩⟩
  obtain ⟨β, -, -, hβ⟩ := valuationDistinct (algebraMap Ω L ∘ b) O
  have H1 := oneBound_2 (algebraMap Ω L ∘ b) O
  have hc : ∀ c ∈ range t ∪ ⋃ i, (T i : Set Ω), O.valuation (algebraMap Ω L c) ≤ UniformBounds.ht (algebraMap Ω L ∘ b) O := fun c hc => by
    obtain ⟨i, rfl⟩ := hb.ge hc
    exact heightBound (algebraMap Ω L ∘ b) O i
  have hT : ∀ i, ∀ c ∈ T i, O.valuation (algebraMap Ω L c) ≤ UniformBounds.ht (algebraMap Ω L ∘ b) O := fun i c m => hc c (.inr (mem_iUnion.2 ⟨i, m⟩))
  choose u _ hu hu' using fun i => h (K i) (O.comap (e i : R →+* L))
  have dg : (Matrix.of fun a b => D' (.inl a) (algebraMap Ω L (t b))) = 1 := by
    ext a b
    exact (isHomogeneousIdentity.dual (.inl a) (.inl b)).trans (by simp [Matrix.one_apply])
  have fromBlocksIdentity := (UniformBounds.DetPermuteExistsMaxTheory.elimEqMatrix tb co.isHomogeneousIdentity e isHomogeneousIdentity.dual).2.2 t u
  rw [dg, Matrix.det_one, one_mul] at fromBlocksIdentity
  obtain ⟨a, a'⟩ := sMemEval vEqZero valuationIff uniformBounds isHomogeneousIdentity o p (m := m) (algebraMap Ω L ∘ t) (fun i b => e i (u i b)) (fun i => e i (evalInProof D (u i))) (fun i => e i (g (K i))) fromBlocksIdentity
    (fun a => ⟨(map_ne_zero _).2 (tb.1.ne_zero a), hc _ (.inl ⟨a, rfl⟩)⟩) fun i => by
      have r := algebraicIndependentEqZero (e i) O H1 (hT _) (hu i)
      rwa [valuationEqMatrix, map_div₀, map_prod] at r
  refine starIdentity p hβ H1 a fun h1 off => a' h1 fun i c => valuationEqOne_29 (e i : R →+* L) O (hu' i (fun c m => ?_) ((comapIffValuation_22 _ O J x).2 (off i)) c)
  exact (O.valuation_le_one_iff _).1 ((congrArg O.valuation ((e i).commutes c)).trans_le ((hT _ c m).trans_eq h1))
end submoduleInProof_65.CeilDivOneCeilDivZeroTheory
