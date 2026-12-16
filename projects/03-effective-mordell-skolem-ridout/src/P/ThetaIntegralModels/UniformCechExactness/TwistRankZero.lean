module
public import P.ThetaIntegralModels.UniformCechExactness.KeyCardHspanDiff
public import P.ThetaIntegralModels.UniformCechExactness.AddMonoidAlgebraSingle
public import P.ThetaIntegralModels.JacobianMinorPatches.BasisDerivationCondition
public import Mathlib.Computability.Partrec

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial UniformCechExactness

namespace UniformCechExactness.RankTwistDiffVertexData

variable {ι B : Type} [CommRing B] (C : RankTwistDiffVertexData ι B)

structure IdealMvPolynomialRankZeroTwistData (𝔞 : Ideal (MvPolynomial ι B)) : Prop where
  rank_zero : C.rank 0 = 1
  hTwistEqZero : ∀ k, C.twist 0 k = 0
  rankMvPolynomial_2 : ∀ v : Fin (C.rank 0) → MvPolynomial ι B,
    (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞

def TwistCondition (r t : ℕ) : Prop := ∀ j ≤ r, ∀ l, C.twist j l ≤ t

end UniformCechExactness.RankTwistDiffVertexData

namespace ExplicitInequalitiesImpl

def explicitInequalities_3 (t r : ℕ) : ℕ := t + 1 - r

def LinearOrderIdealCondition_8 (n₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (B ι : Type) [CommRing B] [Fintype ι] [LinearOrder ι] (C : RankTwistDiffVertexData ι B)
    (𝔞 : Ideal (MvPolynomial ι B)) (t : ℕ) (d₀ : ℤ), C.IdealMvPolynomialRankZeroTwistData 𝔞 →
    (∀ j, j + 2 ≤ Fintype.card ι → C.IteratedPreimageDiffCondition j d₀) → C.TwistCondition (Fintype.card ι) t →
    (∀ c, Module.Flat B (Localization.Away (Ideal.Quotient.mk 𝔞 (X c)))) →
    ∀ (B' ν : Type) [CommRing B'] [Algebra B B'] (q m : ℕ), n₀ t (Fintype.card ι) ≤ m →
      CardFilterCardCondition (endMvPolynomial 𝔞 (ν →₀ B')) (submoduleMvPolynomial_3 𝔞 (ν →₀ B')) q m

theorem primrecInProof_30 : Primrec₂ explicitInequalities_3 :=
  Primrec.nat_sub.comp (Primrec.succ.comp Primrec.fst) Primrec.snd

theorem computableInProof_102 : Computable₂ explicitInequalities_3 := primrecInProof_30.to_comp

theorem LinearOrderIdealCondition_8.mono {n₀ n₁ : ℕ → ℕ → ℕ} (h : LinearOrderIdealCondition_8 n₀)
    (hn : ∀ t r, n₀ t r ≤ n₁ t r) : LinearOrderIdealCondition_8 n₁ :=
  fun B ι _ _ _ C 𝔞 t d₀ hC hex htwImpl hloc B' ν _ _ q m hm =>
    h B ι C 𝔞 t d₀ hC hex htwImpl hloc B' ν q m ((hn _ _).trans hm)

section

variable {B ι : Type} [CommRing B] {C : RankTwistDiffVertexData ι B}

theorem existsTwistCondition (C : RankTwistDiffVertexData ι B) (r : ℕ) : ∃ t, C.TwistCondition r t := by
  refine ⟨(Finset.range (r + 1)).sup fun j => Finset.univ.sup fun l => (C.twist j l).toNat,
    fun j hj l => (Int.self_le_toNat _).trans (Int.ofNat_le.mpr ?_)⟩
  exact (Finset.le_sup (f := fun l => (C.twist j l).toNat) (Finset.mem_univ l)).trans
    (Finset.le_sup (f := fun j => Finset.univ.sup fun l => (C.twist j l).toNat)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

theorem explicitInequalities_10 {j : ℕ}
    (h : ∀ v, (C.diff j).mulVec v = 0 → ∃ u, (C.diff (j + 1)).mulVec u = v) (d₀ : ℤ) :
    C.IteratedPreimageDiffCondition j d₀ :=
  fun _ _ v _ hvImpl => h v hvImpl

variable [Fintype ι] [LinearOrder ι] [Nonempty ι] {𝔞 : Ideal (MvPolynomial ι B)} {t : ℕ} {d₀ : ℤ}

theorem leOrGtCard_2 (hex : ∀ j, j + 2 ≤ Fintype.card ι → C.IteratedPreimageDiffCondition j d₀)
    (htwImpl : C.TwistCondition (Fintype.card ι) t) {m : ℤ} (hm : t < m + Fintype.card ι) (n : ℕ) :
    C.RankFilterCardCondition 0 n m := by
  rcases le_or_gt n (Fintype.card ι) with hn | hn
  · exact keyCard_3 ι B C n m d₀ hn (fun j hj => hex j (by omega))
      fun l => (htwImpl _ (Nat.sub_le _ _) l).trans_lt hm
  · exact cardEqCardLeUniv C n m hn

theorem flatSubmoduleIdentity (hC : C.IdealMvPolynomialRankZeroTwistData 𝔞)
    (hex : ∀ j, j + 2 ≤ Fintype.card ι → C.IteratedPreimageDiffCondition j d₀)
    (htwImpl : C.TwistCondition (Fintype.card ι) t)
    (hloc : ∀ c, Module.Flat B (Localization.Away (Ideal.Quotient.mk 𝔞 (X c)))) {m : ℤ}
    (hm : t < m + Fintype.card ι) : Module.Flat B (C.submoduleIdentity m) :=
  hflatHcharts hzeroHflat ι B C m
    (fun n _ => leOrGtCard_2 hex htwImpl hm n)
    fun J hJImpl => hflatFlat ι B C 𝔞 hC.hTwistEqZero hC.rankMvPolynomial_2 hloc J hJImpl m

theorem toAlgebraHex (hC : C.IdealMvPolynomialRankZeroTwistData 𝔞)
    (hex : ∀ j, j + 2 ≤ Fintype.card ι → C.IteratedPreimageDiffCondition j d₀)
    (htwImpl : C.TwistCondition (Fintype.card ι) t)
    (hloc : ∀ c, Module.Flat B (Localization.Away (Ideal.Quotient.mk 𝔞 (X c))))
    {R : Type} [CommRing R] (φ : B →+* R) (q : ℕ) {m : ℕ}
    (hm : explicitInequalities_3 t (Fintype.card ι) ≤ m) : PDerivationLifts.LinearMapMulLeftCondition (𝔞.map (map φ)) q m := by
  let _ := φ.toAlgebra
  have hex' : ∀ j, j + 2 ≤ Fintype.card ι →
      (C.baseChangeImpl φ).IteratedPreimageDiffCondition j (max d₀ (t + 1 - Fintype.card ι)) := fun j hj =>
    hstepHexactRankTwist ι B R C _ (Fintype.card ι - 1)
      (fun i hi d hd => hex i (by omega) d ((le_max_left _ _).trans hd))
      (fun d hd => flatSubmoduleIdentity hC hex htwImpl hloc
        (by have := (le_max_right _ _).trans hd; omega)) j (by omega)
  exact hrankHtwist ι R (C.baseChangeImpl φ) (𝔞.map (map φ)) hC.rank_zero
    hC.hTwistEqZero (mvPolynomialDiff ι B R φ C 𝔞 hC.rankMvPolynomial_2) q m
    (leOrGtCard_2 hex' htwImpl (by unfold explicitInequalities_3 at hm; omega) q)

end

theorem isEmptyOrNonemptyCardEqZero : LinearOrderIdealCondition_8 explicitInequalities_3 := by
  intro B ι _ _ _ C 𝔞 t d₀ hC hex htwImpl hloc B' ν _ _ q m hm
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine submoduleZeroMem ι B B' ν 𝔞 q m ?_
    rw [Fintype.card_eq_zero, explicitInequalities_3] at hm
    omega
  exact hNInjectiveIdealIdentity ι B B' ν 𝔞 q m
    (toAlgebraHex hC hex htwImpl hloc (algebraMap B B') q hm)

theorem addGt_92 : LinearOrderIdealCondition_8 fun t _ => t + 1 :=
  isEmptyOrNonemptyCardEqZero.mono fun _ _ => Nat.sub_le _ _

theorem rankTwistIdeal (B : Type) [CommRing B] :
    (rankTwist B).IdealMvPolynomialRankZeroTwistData (Ideal.span {X 0}) ∧
      (rankTwist B).TwistCondition 1 1 := by
  refine ⟨⟨rfl, fun _ => rfl, ?_⟩, fun j hj _ => Int.ofNat_le.mpr hj⟩
  change ∀ v : Fin 1 → MvPolynomial (Fin 1) B,
    (∃ u : Fin 1 → _, (Matrix.of fun _ _ : Fin 1 => X 0).mulVec u = v) ↔ ∀ k, v k ∈ _
  intro v
  simp only [funext_iff, Fin.forall_fin_one, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    Matrix.of_apply, Ideal.mem_span_singleton]
  exact ⟨fun ⟨u, hu⟩ => ⟨u 0, hu.symm⟩, fun ⟨a, ha⟩ => ⟨fun _ => a, ha.symm⟩⟩

end ExplicitInequalitiesImpl

end Arithmetic.AbelianHeights
