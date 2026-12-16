import P.ShafarevichVarieties.EffectiveDefinability.IsSaturated

set_option autoImplicit false
noncomputable section
namespace EffectiveDefinability.SuccIterateAevalZeroTheory
open MvPolynomial
def primrecSucc (φ : subringInProof_4) : subringInProof_4 := .supportEqAlgebraMap id (fun _ i => 2 * i + 1) .id (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) .snd)).to₂ φ
theorem primrecSuccIffIsSaturated (K : Type) [Field K] (φ : subringInProof_4) (n : ℕ) (e e' : ℕ → K) : (primrecSucc φ).IsSaturatedImpl K n (ilImpl e e') ↔ φ.IsSaturatedImpl K n e' := by
  show φ.IsSaturatedImpl K n (fun i => ilImpl e e' (2 * i + 1)) ↔ _
  rw [show (fun i => ilImpl e e' (2 * i + 1)) = e' from _root_.funext fun i => by rw [ilImpl, if_neg (by omega), show (2 * i + 1) / 2 = i by omega]]
def valuationLePow (φ : subringInProof_4) : subringInProof_4 := .not (.ex (primrecSucc (.all (.not φ))))
theorem isSaturatedIff_7 (K : Type) [Field K] (φ : subringInProof_4) (k W : ℕ) (e : ℕ → K) : (valuationLePow φ).IsSaturatedImpl K (Nat.pair k W) e ↔ ∀ e', ∃ w < W, φ.IsSaturatedImpl K (Nat.pair k w) e' := by
  show (¬ ∃ e', (primrecSucc (.all (.not φ))).IsSaturatedImpl K _ (ilImpl e e')) ↔ _
  simp only [primrecSuccIffIsSaturated]
  simp [subringInProof_4.IsSaturatedImpl]
theorem isSaturatedIff_3 (ofRealIdentity_5 : MvPolynomialIsAlgClosedCondition) (φ : subringInProof_4) (n : ℕ) (K : Type) [Field K] [IsAlgClosed K] [CharZero K] : φ.IsSaturatedImpl K n 0 ↔ φ.IsSaturatedImpl ℂ n 0 := by
  obtain ⟨T, h⟩ := ofRealIdentity_5 φ n
  simp only [h K, h ℂ, aeval_zero, eq_intCast, ne_eq, Int.cast_eq_zero]
theorem submoduleEqJ (j : ℕ) : dNotMemAdjoin (NatPairUnpairPairTheory.submoduleInProof_24 AnalyticOnNhdBallMapsToKroneckerData) j = j := (Nat.succ_iterate 0 j).trans (zero_add j)

theorem repDetIdentity_3 : EncCondition_2 := by
  rintro depGt_2 ofRealIdentity_5 existsValuationSubringAlgebraMap rep detIdentity_2 abs P ⟨φ, hφ⟩ tot
  have : ∀ s, Nonempty (AnalyticOnNhdBallMapsToKroneckerData s) := fun s => by cases s <;> infer_instance
  let supportLeLog : ℕ → ℕ → Prop := fun k B => ∀ W < B, ¬ (valuationLePow φ).IsSaturatedImpl ℂ (Nat.pair k W) 0
  have rangeIdentity_4 := NatPairUnpairPairTheory.matrixInProof_24.hd (AnalyticOnNhdBallMapsToKroneckerData := AnalyticOnNhdBallMapsToKroneckerData) [.n, .n] .n
  have tB := (NatPairUnpairPairTheory.matrixInProof_24.hd (AnalyticOnNhdBallMapsToKroneckerData := AnalyticOnNhdBallMapsToKroneckerData) [.n] .n).tendstoGtCoeff .n
  have matrixAddBoundGt := ((NatPairUnpairPairTheory.matrixInProof_24.hd (AnalyticOnNhdBallMapsToKroneckerData := AnalyticOnNhdBallMapsToKroneckerData) [] .n).tendstoGtCoeff .n).tendstoGtCoeff .n
  have F := ((NatPairUnpairPairTheory.MatrixPderivGtNotAndCases.pderivGt supportLeLog matrixAddBoundGt tB).and ((NatPairUnpairPairTheory.MatrixPderivGtNotAndCases.pderivGt (· < ·) rangeIdentity_4 tB).and (NatPairUnpairPairTheory.MatrixPderivGtNotAndCases.pderivGt ((valuationLePow φ).IsSaturatedImpl ℂ) (NatPairUnpairPairTheory.matrixInProof_24.ap (c := .n) Nat.pair matrixAddBoundGt rangeIdentity_4) (NatPairUnpairPairTheory.matrixInProof_24.addBound_2 _ .e 0)))).not.all.all.all
  have E : NatPairUnpairPairTheory.subringInProof_10 fun M : AlgebraicNumbersMatrixIntermediate => ∀ x B W, ¬ (M.pderivGt (a := .n) (b := .n) supportLeLog x B ∧ M.pderivGt (a := .n) (b := .n) (· < ·) W B ∧
      M.pderivGt (a := .n) (b := .e) ((valuationLePow φ).IsSaturatedImpl ℂ) (M.ap (a := .n) (b := .n) (c := .n) Nat.pair x W) (M.addBound_2 (a := .e) 0)) := ⟨_, F, fun x B W h => h.1 W h.2.1 h.2.2, fun _ h => h⟩
  obtain ⟨G, g, hG⟩ := depGt_2 subInProof_46 AnalyticOnNhdBallMapsToKroneckerData .n (0 : ℕ) (fun a _ : ℕ => a + 1) (· < ·) supportLeLog (((E.depGt (rep.1 _ Primrec₂.natPair)).depGt (detIdentity_2.depGt (abs (valuationLePow φ)))).mono (by
    rintro M ⟨⟨a, b⟩, ⟨⟨K, mulEqCard, c1, c2⟩, -⟩, d⟩ k B h u
    obtain ⟨W, hW⟩ := existsValuationSubringAlgebraMap (primrecSucc φ) (Nat.pair k) 0 fun e => (tot k e).imp fun w v => (primrecSuccIffIsSaturated ℂ φ _ 0 e).2 ((hφ (k, w) e).1 v)
    refine a (dNotMemAdjoin M k) B (dNotMemAdjoin M (W + 1)) ⟨u, h _, ?_⟩
    rw [b, d K mulEqCard, isSaturatedIff_7, ← isSaturatedIff_7 _ φ k _ 0, isSaturatedIff_3 ofRealIdentity_5, isSaturatedIff_7]
    exact fun e => (hW e).imp fun w v => ⟨Nat.lt_succ_of_le v.1, (primrecSuccIffIsSaturated ℂ φ _ 0 e).1 v.2⟩))
  refine ⟨G, g, fun k e => by_contra fun n => hG k (G k + 1) (fun j h => (congrArg (fun x : ℕ => x < G k + 1) (submoduleEqJ j)).mpr (Nat.lt_succ_of_le h)) ((congrArg (supportLeLog · (G k + 1)) (submoduleEqJ k)).mpr fun W h v => n ?_)⟩
  obtain ⟨w, w1Impl, w2Impl⟩ := (isSaturatedIff_7 ℂ φ k W 0).1 v e
  exact ⟨w, by omega, (hφ (k, w) e).2 w2Impl⟩
end EffectiveDefinability.SuccIterateAevalZeroTheory
