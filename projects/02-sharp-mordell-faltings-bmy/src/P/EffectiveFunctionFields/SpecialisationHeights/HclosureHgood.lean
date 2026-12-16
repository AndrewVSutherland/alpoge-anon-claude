import P.EffectiveFunctionFields.SpecialisationHeights.ValuationConditionCondition
import P.EffectiveFunctionFields.SpecialisationHeights.Height

noncomputable section

namespace Arithmetic.MilnorWood.Cone
open MvPolynomial NumberField Module Arithmetic.V.EffectiveForm TupleHeightInequality CoversAndRothBounds

private theorem bStrictBound_3 {G : ℕ → ℕ} (h : Arithmetic.V.EffectiveForm.ValuationCondition G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (lt_of_lt_of_le (by omega : b < b + 2) (Nat.le_self_pow (by omega) (b + 2))) (h.2 b)

private theorem mulBoundInProof_379 {G : ℕ → ℕ} (h : Arithmetic.V.EffectiveForm.ValuationCondition G) {b x y : ℕ} (hx : x ≤ b) (hy : y ≤ b) :
    x * y ≤ G b :=
  calc x * y ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := h.2 b

private theorem powBoundInProof_173 {G : ℕ → ℕ} (h : Arithmetic.V.EffectiveForm.ValuationCondition G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact h.1.iterate i (Function.id_le_iterate_of_id_le (fun c => (bStrictBound_3 h c).le) k b)

private theorem boundedDegree {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : Bounded g P) (hg : g ≤ g') :
    Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem exceptionalInProof {e e' : ℕ} {σ K : Type} [CommRing K] {t : σ → K} (h : Exceptional e t)
    (he : e ≤ e') : Exceptional e' t := by
  obtain ⟨H, hH, hb, ht⟩ := h
  exact ⟨H, hH, boundedDegree hb he, ht⟩

private theorem algOfSize {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : AlgOfSize g y x)
    (hg : g ≤ g') : AlgOfSize g' y x :=
  exceptionalInProof h hg

private theorem sizeBound_2 {Q : System} {g g' : ℕ} (h : Q.CardNatAbsCondition g) (hg : g ≤ g') : Q.CardNatAbsCondition g' :=
  ⟨h.1.trans hg, fun i => ⟨boundedDegree (h.2 i).1 hg, fun S => ⟨boundedDegree ((h.2 i).2 S).1 hg,
    boundedDegree ((h.2 i).2 S).2 hg⟩⟩⟩

private theorem huInProof_2 {n g g' : ℕ} {K : Type} [Field K] [CharZero K] {z : Fin n → K} (h : IndexMatrixCondition g z) (hg : g ≤ g') :
    IndexMatrixCondition g' z := by
  obtain ⟨hi, hn, s, hs, w, hw, hgen⟩ := h
  exact ⟨hi, hn.trans hg, s, hs.trans hg, w, fun l => algOfSize (hw l) hg, hgen⟩

private theorem famInProof_5 {n r s s' : ℕ} {X : submoduleInProof_4 n} {e : Fin r → X.K} (h : X.FamImpl s e) (hs : s ≤ s') :
    X.FamImpl s' e :=
  ⟨h.1.trans hs, fun i => algOfSize (h.2 i) hs⟩

private theorem sizeDim {Q : System} {n s s' : ℕ} {X : submoduleInProof_4 n} {x : Fin Q.N → X.K} (h : Q.IntermediateFieldValMaskMaskData X s x)
    (hs : s ≤ s') : Q.IntermediateFieldValMaskMaskData X s' x := by
  obtain ⟨hQ, hspImpl, ⟨hptImpl, splitsMinpoly, hc, hp₀, hτ⟩, hz⟩ := h
  refine ⟨sizeBound_2 hQ hs, huInProof_2 hspImpl hs, ⟨hptImpl, splitsMinpoly, hc.trans (by exact_mod_cast hs), hp₀, hτ⟩,
    fun z hz' => ⟨famInProof_5 (hz z hz').1 hs, fun p hp => ?_⟩⟩
  obtain ⟨a, ha, hpowImpl⟩ := (hz z hz').2 p hp
  exact ⟨a, algOfSize ha hs, hpowImpl⟩

private theorem overMonomial {n s s' : ℕ} {X : submoduleInProof_4 n} {E F : Type} [Field E] [Field F] [Algebra F E] {z : FieldPointAbsoluteValueStrictData X.K E}
    (h : X.Over z F s) (hs : s ≤ s') : X.Over z F s' := by
  obtain ⟨hn, hτ, r, w, hw, hgen, hadj⟩ := h
  exact ⟨hn.trans hs, hτ, r, w, famInProof_5 hw hs, hgen, hadj⟩

theorem hclosureHgood : ValuationConditionCondition_27 := by
  intro hP hGLeMul hSM G G' hG hclosureImpl coeApply infinitePlaceInProof_45 g Q hQ hL hF F _ _ hdegImpl x S hptImpl hS hgood
  obtain ⟨hbase, -, hnz, -⟩ := hL.point F x hptImpl
  obtain ⟨p₀, hp₀, hx₀⟩ := hnz _ hbase
  have hwt : 0 < Q.wt p₀ := hL.weights.2.2 p₀ hp₀
  have hN : Q.N ≤ g := by have := hQ.1; omega
  obtain ⟨s, n, T, hgs, hnN, hSystem_13, hexc, halg⟩ :=
    hclosureImpl g Q.N F (fun p => Q.pow x p / Q.pow x p₀) hN
  have hs1 : s ≤ G s := (bStrictBound_3 hG s).le
  have hHdiscIdentity : ¬ Exceptional (G (G^[3] s)) fun l => Q.pow x (T l) / Q.pow x p₀ := fun h =>
    hexc (exceptionalInProof h (by
      rw [← Function.iterate_succ_apply' G 3 s]
      exact powBoundInProof_173 hG (by norm_num) s))
  obtain ⟨X, E, _, _, _, z, x', schemeInProof_20, hSupportIdentity_2, hFieldIdentity, leMaxRight, uniformPointsHbasisApply, skelInProof_3, idealSpan_48⟩ :=
    coeApply s (G^[3] s) n Q F x p₀ T (sizeBound_2 hQ hgs) hL hptImpl hwt hx₀ (hnN.trans (hN.trans hgs))
      (hs1.trans ((bStrictBound_3 hG _).le.trans (bStrictBound_3 hG _).le)) hHdiscIdentity halg
  have := schemeInProof_20
  have hs2Impl : G s ≤ G (G s) := (bStrictBound_3 hG (G s)).le
  have hFinrankEqBy_42 : finrank ℚ E ≤ G (G s) := by
    rw [← Module.finrank_mul_finrank ℚ F E]
    exact mulBoundInProof_379 hG (hdegImpl.trans (hgs.trans hs1)) hSupportIdentity_2
  obtain ⟨a, b, ha, hb, hfin, hle⟩ := infinitePlaceInProof_45 (G (G s)) n Q X F E z x' S hL hF (sizeDim uniformPointsHbasisApply hs2Impl)
    (overMonomial hFieldIdentity hs2Impl) hFinrankEqBy_42 leMaxRight hS idealSpan_48 fun v hvImpl hW => hGLeMul Q F E x (z.val ∘ x') S hL skelInProof_3 hgood v hvImpl hW
  obtain ⟨E₁, _, _, _, a₁, b₁, ha₁, hb₁, hSupportEqBy, hle₁⟩ := hSM Q F E x (z.val ∘ x') _ hL skelInProof_3 ⟨a, b, ha, hb, hfin, hle⟩
  refine ⟨E₁, inferInstance, inferInstance, inferInstance, a₁, b₁, ha₁, hb₁, hSupportEqBy, hle₁.trans ?_⟩
  have hprime : 0 ≤ primeSum S := (hP.1 F S S).1
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    have h := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast h
  have hDerivativeIdentity_2 : (g : ℝ) ≤ (G (G s) : ℝ) := by exact_mod_cast hgs.trans (hs1.trans hs2Impl)
  have hε : (1 : ℝ) / ((G (G s) : ℕ) + 1) ≤ 1 / ((g : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hB : (G (G (G s)) : ℝ) ≤ (G' g : ℝ) := by
    have : G (G (G s)) ≤ G^[99] s := by
      show G^[3] s ≤ _
      exact powBoundInProof_173 hG (by norm_num) s
    exact_mod_cast this.trans hSystem_13
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  gcongr

end Arithmetic.MilnorWood.Cone
