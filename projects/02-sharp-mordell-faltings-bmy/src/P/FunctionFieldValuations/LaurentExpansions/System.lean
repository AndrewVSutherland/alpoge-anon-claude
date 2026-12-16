import P.FunctionFieldValuations.LaurentExpansions.GenSubring

namespace Arithmetic.FunctionFieldValuations.LaurentExpansions
open AlgebraicFunctionFields.V
open scoped Classical

theorem systemInProof_7 (h : ValuationSubringData_9) : LaurentExpansions.System := by
  intro K L _ _ _ _ _ _ W hW f hf x u hu hD s hs
  obtain ⟨differentiableOnIdentity, hb⟩ := (h.basic K L W hW).2.2.2.2 x
  obtain ⟨l1, -, expLeNorm, logLeMul, -⟩ := h.contractInProof K L W hW f hf _ differentiableOnIdentity
  obtain ⟨φ, m, mU, tr⟩ : ∃ φ ∈ ({f, f⁻¹} : Set L), φ ∈ bijectiveKer W x ∧ Transcendental K φ :=
    ((bijectiveKer W x).mem_or_inv_mem f).elim (fun a => ⟨f, .inl rfl, a, hf⟩) fun a =>
      ⟨f⁻¹, .inr rfl, a, fun b => hf (IsAlgebraic.inv_iff.1 b)⟩
  obtain ⟨G, g1, g2⟩ := h.finite K L W hW φ tr
  have l := l1 φ m mU
  have cl : subringInProof_23 W.toSubring φ ≤ detLog W f (bijectiveKer W x) := fun z hz =>
    (l z).2 ⟨1, Subring.one_mem _, map_one _, by rwa [one_mul]⟩
  have gc : gen W.toSubring {φ} ≤ subringInProof_23 W.toSubring φ := fun z hz =>
    subringIffIsIntegral.2 (isIntegral_algebraMap (x := (⟨z, hz⟩ : gen W.toSubring {φ})))
  have cg : subringInProof_23 W.toSubring φ ≤ gen W.toSubring ((insert φ G : Finset L) : Set L) := fun z hz => by
    have := g2 z hz
    clear hz
    induction this using Submodule.span_induction with
    | mem y hy => exact genMembership (by simp [Finset.mem_coe.1 hy])
    | zero => exact Subring.zero_mem _
    | add y z _ _ a b => exact Subring.add_mem _ a b
    | smul a y _ b => exact Subring.mul_mem _ (genBound_2 le_rfl (by simp) a.2) b
  refine OneMemPowFinParamTheory.matrixCard (R := W.toSubring) hu (fun z hz => (hb z).2.1.1 (expLeNorm hz)) hD (insert φ G)
    (le_trans (genBound.2 ⟨fun a ha => gc (algebraMapMemGen ha), fun z hz => ?_⟩) cl) (fun z hz => ?_) s hs
  · rcases Finset.mem_insert.1 hz with rfl | hz
    exacts [gc (genMembership rfl), g1 hz]
  · obtain ⟨σ, a, b, c⟩ := (l z).1 hz
    exact ⟨σ, cg a, fun e => by simp [e] at b, logLeMul σ (cl a) b, cg c⟩

end Arithmetic.FunctionFieldValuations.LaurentExpansions
