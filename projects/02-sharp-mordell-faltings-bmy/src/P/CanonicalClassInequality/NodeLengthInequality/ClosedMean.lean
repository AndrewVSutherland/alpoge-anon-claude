import P.CanonicalClassInequality.NodeLengthInequality.ArithmeticFixedDegreeCondition
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical Matrix

theorem closedMean : ArithmeticCondition_264 := by
  intro k prodEqZero existsCastSubmatrix hT hB hN hG L Ω K _ _ _ _ _ t x hb hK A A' hA r κ ν P G D IsOpenIsConnectedCondition MatrixPderivGtNotAndCases h B z hI hn ε e M hε he hM
  have := hK.closed
  have aevalEqZero := k.meanInProof hb
  obtain ⟨⟨m, hm⟩, -, hm'⟩ := hT L Ω t hb _ ν h.spanRange_3 ε hε
  have hg := hG L Ω K t x hb hK A A' hA r κ ν P G D IsOpenIsConnectedCondition MatrixPderivGtNotAndCases h ε e m M he hm hM
  have hf : EffectiveFormCondition L Ω B (ringHomBound K t) := by
    rw [ringHomBound, idealInclusion, dif_pos ⟨1, by simp, one_ne_zero⟩]
    exact hI.finInProof_2 _
  have top : ∀ N, B N (M (.last _) - D) = B N (IsOpenIsConnectedCondition - MatrixPderivGtNotAndCases) := fun N =>
    (prodEqZero.statement_eq_proof_type L Ω K t x hb hK B hI N _).1 _ 1 one_ne_zero fun V hV => by
      obtain ⟨b, hV⟩ := (prodEqZero.under L Ω t hb K V).1.1 hV
      obtain ⟨u, hu⟩ := (existsCastSubmatrix K V).1 (IsOpenIsConnectedCondition - MatrixPderivGtNotAndCases)
      exact ⟨u, ((hg b V hV).1 u).2 hu, by rwa [one_mul]⟩
  have two : ∀ (i : Fin (r + 1)) N, EffectiveFormCondition L Ω B N → polynomialIdentity_2 (Ω := Ω) ν ε i * B N (ringHomBound K t) ≤ B N (M i.castSucc - D) ∧
      B N (M i.castSucc - D) ≤ polynomialIdentity_2 (Ω := Ω) ν ε i * B N (ringHomBound K t) + B N MatrixPderivGtNotAndCases := fun i N hN => by
    obtain ⟨h0, h1, h2⟩ := hm' m hm i
    have e1 : (fun b => -logLeNatAbs (b.1 (m b i i)⁻¹)) = (-1 : ℝ) • fun b : FieldPointAbsoluteValueStrictData L t => -logLeNatAbs (b.1 (m b i i)) :=
      funext fun b => by simp [logInvEq]
    have p1 := hB L Ω K t x hb hK B N _ (fun b => m b i i) hN h0 h1 fun b V hV u hu => ((hg b V hV).2.1 i u).1 hu
    have p2 := hB L Ω K t x hb hK B N _ (fun b => (m b i i)⁻¹) hN (fun b => inv_ne_zero (h0 b))
      (e1 ▸ aevalEqZero.map₂ (fun u _ => (-1 : ℝ) * u) _ _ (by simp) h1 h1) fun b V hV u hu => ((hg b V hV).2.1 i u).2 hu
    rw [e1, aevalEqZero.vInProof.smul _ _ h1, map_sub] at p2
    rw [h2] at p1 p2
    exact ⟨p1, by linarith⟩
  have submoduleZMod_11 : ∀ i : Fin (r + 1), B (ringHomBound K t) (M i.castSucc - D) = 0 := fun i => by
    have := two i _ hf
    rw [hn.rangeIdentity_3, hn.submoduleZMod_2] at this
    linarith [this.1, this.2]
  refine ⟨by rw [top, map_sub, hn.SubSubalgebraCondition, sub_zero], by rw [top, map_sub, hn.submoduleZMod_2, sub_zero], fun i => ⟨?_, submoduleZMod_11 i⟩,
    fun a ha ha' => ?_⟩
  · have := two i _ hn.parInProof_7
    rw [hn.SubSubalgebraCondition, hI.symm IsOpenIsConnectedCondition (ringHomBound K t)] at this
    linarith [this.1, this.2]
  have low : ∀ i : Fin r, B (M i.castSucc.castSucc - D) (M i.castSucc.castSucc - D) = 0 := fun i => by
    rw [(prodEqZero.statement_eq_proof_type L Ω K t x hb hK B hI _ _).2 _ (hm' m hm i.castSucc).2.1 fun b =>
      ⟨_, (neg_neg _).symm, fun V hV => (hg b V hV).2.2 a ha (fun e => ha' b e V hV) i⟩, hI.symm, submoduleZMod_11, mul_zero]
  obtain ⟨n1, n2Impl⟩ := hN L Ω K t x hb hK B hI _ r G e M hM
  have t1 : B (M (.last _) - D) (M (.last _) - D) = B IsOpenIsConnectedCondition IsOpenIsConnectedCondition + B MatrixPderivGtNotAndCases MatrixPderivGtNotAndCases := by
    rw [top, hI.symm, top]
    simp only [map_sub, LinearMap.sub_apply, hn.SubSubalgebraCondition, hI.symm MatrixPderivGtNotAndCases IsOpenIsConnectedCondition]
    ring
  have t2 : B (M (.last _)) MatrixPderivGtNotAndCases = -B MatrixPderivGtNotAndCases MatrixPderivGtNotAndCases := by
    have := top MatrixPderivGtNotAndCases
    rw [map_sub, map_sub, hI.symm MatrixPderivGtNotAndCases D, hI.symm MatrixPderivGtNotAndCases IsOpenIsConnectedCondition, hn.MatrixDetCondition_4, hn.SubSubalgebraCondition, hI.symm MatrixPderivGtNotAndCases (M _)] at this
    linarith
  have a2 := (two (.last r) _ n2Impl).1
  have a1 := (two (.last r) _ n1).2
  have a0 := (two (.last r) _ hn.parInProof_19).2
  have a3 := submoduleZMod_11 (.last r)
  rw [hI.symm, LinearMap.map_sub₂] at a3
  rw [LinearMap.map_add₂, LinearMap.map_add₂] at a2
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Finset.sum_eq_zero fun i _ => low i, t1, LinearMap.map_sub₂]
  rw [hn.MatrixDetCondition_4, ← sub_eq_zero.1 a3] at a0
  linarith [hn.hcoordEachInl]

end Arithmetic.Parshin.CanonicalClassInequality
