import P.CurvesOverFunctionFields.SlopeInequality.Inter
import P.CurvesOverFunctionFields.SlopeInequality.AddMonoidHomMk

namespace Arithmetic.FunctionFieldCurves.SlopeInequality

open Module TensorProduct
open scoped NNReal Classical

theorem aevalIff_45 : InterCondition_10 := by
  intro cl hK hD hL k F _ _ _ _ X E i P hi
  obtain ⟨hloc, evalEqPow⟩ := hK k F X
  have hz := P.evalIdentity_6 cl.ratFunc_3
  have hz0Impl := P.aevalIffNeZero cl.ratFunc_3
  set z := P.aevalIff_4
  obtain ⟨h0, hKP⟩ := X.valuationIdentityDistinct cl.ratFunc cl.frameCondition cl.derivationCondition cl.ratFunc_9 P hz
  have aevalEqPolynomial := (hD k F X P z hz).2
  set δ := (X.D z)⁻¹ • X.D with hδ
  let V : Submodule k F := (pImpl k E).comap (LinearMap.mulLeft k (z ^ (-E P))) ⊓ detLog P 0
  have reg : ∀ j, ∀ s ∈ box (detLog P 0) V, P.oneLeFinrank 0 (idealIdentity δ j s) := fun j s hs =>
    submoduleISupInduction (p := fun s => P.oneLeFinrank 0 (idealIdentity δ j s))
      (fun u hu q hq => by
        simpa [idealIdentityEqPow] using P.algebraMapInProof_3 cl.unfoldVAdd ((hloc _ _ _).1 hu) ((aevalEqPolynomial q ((hloc _ _ _).1 hq.2)).1 j))
      (fun s s' h h' => by rw [map_add]; exact cl.addValuationWithTop k F P 0 _ _ h h') hs
  have smImpl : ∀ f, P.oneLeFinrank 0 f → ∀ s ∈ box (detLog P 0) V, f • s ∈ box (detLog P 0) V := fun f hf s hs =>
    boxMembership_2 (fun u hu => (hloc _ _ _).2 (by simpa using P.algebraMapInProof_3 cl.unfoldVAdd hf ((hloc _ _ _).1 hu))) hs
  have main : ∀ m ≤ i, ∃ t ∈ box (detLog P 0) V ⊓ valuationBound_4 δ m, idealIdentity δ m t = 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro hm
    obtain ⟨q, hq, hq0Impl, ho⟩ : ∃ q ∈ V, q ≠ 0 ∧ P.valuationIdentity q = m := by
      obtain ⟨f, hf, rEqZero, ho⟩ := (evalEqPow (E - .single P (m : ℤ))).2.2.2.2.1 (by rw [aevalLeTotalDegree, finsuppEqMul]; omega) P
      have h1 : P.valuationIdentity (z ^ E P * f) = m := by
        rw [cl.unfoldVAdd k F P _ _ (zpow_ne_zero _ hz0Impl) rEqZero, P.valuationIdentityIdentity cl.unfoldVAdd hz0Impl, hz]
        simp only [Finsupp.sub_apply, Finsupp.single_eq_same] at ho
        omega
      refine ⟨_, ⟨?_, (hloc _ _ _).2 (Or.inr (by omega))⟩, mul_ne_zero (zpow_ne_zero _ hz0Impl) rEqZero, h1⟩
      have := withZeroExpLeExpLe cl.placeCondition (sub_le_self E (Finsupp.single_nonneg.2 (by positivity))) hf
      simpa [zpow_ne_zero _ hz0Impl] using this
    obtain ⟨q1Impl, q2Impl⟩ := aevalEqPolynomial q (Or.inr (by omega))
    have q3Impl := (q2Impl m).1 (Or.inr ho.ge)
    have q4Impl : ¬P.oneLeFinrank 1 (δ^[m] q) := fun h => by
      have := (q2Impl (m + 1)).2 fun j hj => (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (q3Impl j) fun e =>
        e ▸ (P.iffAlgebraMap cl (q1Impl m)).2 h
      rw [P.valuationIdentityIff hq0Impl] at this
      omega
    have elim : ∀ j ≤ m, ∃ r ∈ box (detLog P 0) V ⊓ valuationBound_4 δ j, ∀ l, P.oneLeFinrank 1 (idealIdentity δ l r - δ^[l] q) := by
      intro j
      induction j with
      | zero => exact fun _ => ⟨1 ⊗ₜ q, ⟨boxMembership ((hloc _ _ _).2 (Or.inr (P.valuationIdentityIffExp cl.unfoldVAdd).ge)) hq,
          by simp [placeAeval]⟩, fun l => Or.inl (by simp [idealIdentityEqPow])⟩
      | succ j ihjImpl =>
        intro hj
        obtain ⟨r, hr, h⟩ := ihjImpl (by omega)
        obtain ⟨t, ht, ht1Impl⟩ := ih j (by omega) (by omega)
        have h1 : P.oneLeFinrank 1 (idealIdentity δ j r) := by
          simpa using cl.addValuationWithTop k F P 1 _ _ (h j) ((P.iffAlgebraMap cl (q1Impl j)).1 (q3Impl j (by omega)))
        refine ⟨r - idealIdentity δ j r • t, ⟨sub_mem hr.1 (smImpl _ (reg j r hr.1) t ht.1), ?_⟩, fun l => ?_⟩
        · rw [valuationBoundIdentity_14]
          exact ⟨sub_mem hr.2 (valuationBoundMembership _ ht.2), by simp [idealIdentityIdentity_9, ht1Impl]⟩
        · rw [map_sub, idealIdentityIdentity_9, sub_right_comm]
          exact P.subEqAddNeg cl.unfoldVAdd cl.addValuationWithTop (h l) (by simpa using P.algebraMapInProof_3 cl.unfoldVAdd h1 (reg l t ht.1))
    obtain ⟨r, hr, h⟩ := elim m le_rfl
    have h1 : ¬P.oneLeFinrank 1 (idealIdentity δ m r) := fun h' => q4Impl (by simpa using P.subEqAddNeg cl.unfoldVAdd cl.addValuationWithTop h' (h m))
    have h2 : idealIdentity δ m r ≠ 0 := fun h' => h1 (Or.inl h')
    have h3 := reg m r hr.1
    rw [P.valuationIdentityIff h2] at h1 h3
    exact ⟨(idealIdentity δ m r)⁻¹ • r, ⟨smImpl _ (P.inrOrderIdentity cl h2 (by omega)) r hr.1, valuationBoundMembership _ hr.2⟩,
      by rw [idealIdentityIdentity_9, inv_mul_cancel₀ h2]⟩
  obtain ⟨t, ht, ht1Impl⟩ := main i le_rfl
  obtain ⟨h1, h2⟩ := hL k F δ (X.D z) (z ^ E P * (X.D z)⁻¹ ^ i) (z ^ (-E P)) i t ht.2
  rw [hδ, smul_inv_smul₀ h0] at h1 h2
  refine ⟨_, ⟨mulMemBox (U' := V) (fun u hu => (hloc _ _ _).2 ?_) (fun q hq => hq.1) ht.1, h1⟩, ?_⟩
  · have : P.valuationIdentity (z ^ E P * (X.D z)⁻¹ ^ i) = E P + i * X.K P := by
      rw [cl.unfoldVAdd k F P _ _ (zpow_ne_zero _ hz0Impl) (pow_ne_zero _ (inv_ne_zero h0)), P.valuationIdentityIdentity cl.unfoldVAdd hz0Impl, hz,
        P.orderIdentity_3 cl.unfoldVAdd (inv_ne_zero h0), P.orderIdentity cl.unfoldVAdd h0, hKP, mul_one]
    simpa using P.algebraMapInProof_3 cl.unfoldVAdd (Or.inr this.ge) ((hloc _ _ _).1 hu)
  · rw [h2, ← hδ, ht1Impl, zpow_neg, inv_pow]
    have := zpow_ne_zero (E P) hz0Impl
    field_simp

end Arithmetic.FunctionFieldCurves.SlopeInequality
