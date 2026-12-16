import Mathlib
import P.EllipticTranscendence.PeriodLattices.Hyp
import P.EllipticTranscendence.UnlikelyIntersections.MvPolynomialAlgebraMap
import P.EllipticTranscendence.PeriodLattices.AddGt
import P.EllipticTranscendence.PeriodLattices.ArithmeticAbelianHeights

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.Z.CardLtIffNeUnivCardSdiffAddCardTheory

open JInvariantUnlikelyIntersections (DiscriminantCondition IsCMImpl)

noncomputable section


theorem evalIdentity_44 (h2f : OfFunCondition_4) {β : Type} [Finite β] [Nonempty β] {Q : ℕ → β → Prop}
    (h : ∀ᶠ m in hyp, ∃ d, Q m d) : ∃ d, ∀ᶠ m in hyp, Q m d := by
  classical
  obtain ⟨b, hb⟩ := h2f β (fun m => if hm : ∃ d, Q m d then hm.choose else Classical.arbitrary β)
  refine ⟨b, (h.and hb).mono fun m hm => ?_⟩
  obtain ⟨hm1, hm2Impl⟩ := hm
  rw [dif_pos hm1] at hm2Impl
  exact hm2Impl ▸ hm1.choose_spec

theorem existsArbitraryMono {β : Type} [Nonempty β] {Q : ℕ → β → Prop}
    (h : ∀ᶠ m in hyp, ∃ d, Q m d) : ∃ d : ℕ → β, ∀ᶠ m in hyp, Q m (d m) := by
  classical
  refine ⟨fun m => if hm : ∃ d, Q m d then hm.choose else Classical.arbitrary β,
    h.mono fun m hm => ?_⟩
  simp only [dif_pos hm]
  exact hm.choose_spec

abbrev modelInProof_2 : Type := FractionRing subringInProof_2

open Classical in
def toM (f : IooCarrier → ℂ) : modelInProof_2 := if h : f ∈ subringInProof_2 then algebraMap subringInProof_2 modelInProof_2 ⟨f, h⟩ else 0

theorem toMEqAlgebraMap {f : IooCarrier → ℂ} (h : f ∈ subringInProof_2) : toM f = algebraMap subringInProof_2 modelInProof_2 ⟨f, h⟩ := by
  rw [toM, dif_pos h]

theorem toMIff {f g : IooCarrier → ℂ} (hf : f ∈ subringInProof_2) (hg : g ∈ subringInProof_2) : toM f = toM g ↔ f = g := by
  rw [toMEqAlgebraMap hf, toMEqAlgebraMap hg]
  constructor
  · intro h
    exact congrArg Subtype.val (IsFractionRing.injective subringInProof_2 modelInProof_2 h)
  · intro h
    subst h
    rfl

theorem toMIff_2 {f : IooCarrier → ℂ} (hf : f ∈ subringInProof_2) : toM f = 0 ↔ f = 0 := by
  rw [toMEqAlgebraMap hf]
  constructor
  · intro h
    exact congrArg Subtype.val (IsFractionRing.injective subringInProof_2 modelInProof_2 (h.trans (map_zero _).symm))
  · intro h
    subst h
    exact map_zero (algebraMap subringInProof_2 modelInProof_2)

theorem algebraMapMembership (c : ℂ) : (fun _ : IooCarrier => c) ∈ subringInProof_2 := subringInProof_2.algebraMap_mem c

theorem toMEqAlgebraMap_2 (c : ℂ) : toM (fun _ => c) = algebraMap ℂ modelInProof_2 c := by
  rw [toMEqAlgebraMap (algebraMapMembership c), IsScalarTower.algebraMap_apply ℂ subringInProof_2 modelInProof_2]
  rfl

theorem toMIdentity {f g : IooCarrier → ℂ} (hf : f ∈ subringInProof_2) (hg : g ∈ subringInProof_2) : toM (f * g) = toM f * toM g := by
  rw [toMEqAlgebraMap hf, toMEqAlgebraMap hg, toMEqAlgebraMap (subringInProof_2.mul_mem hf hg), ← map_mul]
  rfl

theorem toMIdentity_2 {f g : IooCarrier → ℂ} (hf : f ∈ subringInProof_2) (hg : g ∈ subringInProof_2) : toM (f + g) = toM f + toM g := by
  rw [toMEqAlgebraMap hf, toMEqAlgebraMap hg, toMEqAlgebraMap (subringInProof_2.add_mem hf hg), ← map_add]
  rfl

theorem toMIdentity_4 {f g : IooCarrier → ℂ} (hf : f ∈ subringInProof_2) (hg : g ∈ subringInProof_2) : toM (f - g) = toM f - toM g := by
  rw [toMEqAlgebraMap hf, toMEqAlgebraMap hg, toMEqAlgebraMap (subringInProof_2.sub_mem hf hg), ← map_sub]
  rfl

theorem toMIdentity_3 {f : IooCarrier → ℂ} (hf : f ∈ subringInProof_2) (k : ℕ) : toM (f ^ k) = toM f ^ k := by
  rw [toMEqAlgebraMap hf, toMEqAlgebraMap (subringInProof_2.pow_mem hf k), ← map_pow]
  rfl

theorem mvPolynomialEqToM {σ : Type} (P : MvPolynomial σ ℂ) (f : σ → IooCarrier → ℂ) (hf : ∀ j, f j ∈ subringInProof_2) :
    (fun s => MvPolynomial.eval (fun j => f j s) P) ∈ subringInProof_2 ∧
      MvPolynomial.eval₂ (algebraMap ℂ modelInProof_2) (fun j => toM (f j)) P =
        toM (fun s => MvPolynomial.eval (fun j => f j s) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, MvPolynomial.eval₂_C]
    exact ⟨algebraMapMembership a, (toMEqAlgebraMap_2 a).symm⟩
  | add p q hp hq =>
    have e : (fun s => MvPolynomial.eval (fun j => f j s) (p + q)) =
        (fun s => MvPolynomial.eval (fun j => f j s) p) +
          (fun s => MvPolynomial.eval (fun j => f j s) q) := by
      funext s
      simp
    rw [e, MvPolynomial.eval₂_add, hp.2, hq.2, toMIdentity_2 hp.1 hq.1]
    exact ⟨subringInProof_2.add_mem hp.1 hq.1, rfl⟩
  | mul_X p j hp =>
    have e : (fun s => MvPolynomial.eval (fun j => f j s) (p * MvPolynomial.X j)) =
        (fun s => MvPolynomial.eval (fun j => f j s) p) * f j := by
      funext s
      simp
    rw [e, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hp.2, toMIdentity hp.1 (hf j)]
    exact ⟨subringInProof_2.mul_mem hp.1 (hf j), rfl⟩

theorem mvPolynomialEqFilter_2 {β : Type} [CommRing β] {σ : Type} (P : MvPolynomial σ ℂ) (f : ℂ →+* β)
    (g : ℂ →+* UnlikelyIntersections.Z.DualNumberInProof β) (hg : ∀ a, g a = ((fun _ => f a : ℕ → β) : UnlikelyIntersections.Z.DualNumberInProof β)) (u : ℕ → σ → β) :
    MvPolynomial.eval₂ g (fun j => ((fun m => u m j : ℕ → β) : UnlikelyIntersections.Z.DualNumberInProof β)) P =
      ((fun m => MvPolynomial.eval₂ f (u m) P : ℕ → β) : UnlikelyIntersections.Z.DualNumberInProof β) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval₂_C]
    exact hg a
  | add p q hp hq =>
    simp only [MvPolynomial.eval₂_add, hp, hq]
    rfl
  | mul_X p j hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hp]
    rfl

theorem dualNumberIff {β : Type} [Zero β] (u : ℕ → β) :
    ((u : ℕ → β) : UnlikelyIntersections.Z.DualNumberInProof β) = 0 ↔ ∀ᶠ m in hyp, u m = 0 := by
  rw [← Filter.Germ.coe_zero, Filter.Germ.coe_eq]
  rfl

def mvPolynomialMvPolynomial_2 {mvPolynomialInProof : IntermediateField ℚ ℂ} (hQb : algebraicClosure ℚ ℂ ≤ mvPolynomialInProof) {n : ℕ} (i k : Fin n)
    (Ψ : Polynomial (Polynomial JInvariantUnlikelyIntersections.AlgebraicNumbersImpl)) : MvPolynomial (Fin n) mvPolynomialInProof :=
  Polynomial.eval₂ (Polynomial.eval₂RingHom
    (MvPolynomial.C.comp (IntermediateField.inclusion hQb).toRingHom) (MvPolynomial.X i))
    (MvPolynomial.X k) Ψ

theorem mvPolynomialEqPolynomial_26 {mvPolynomialInProof : IntermediateField ℚ ℂ} (hQb : algebraicClosure ℚ ℂ ≤ mvPolynomialInProof) {n : ℕ}
    (i k : Fin n) (Ψ : Polynomial (Polynomial JInvariantUnlikelyIntersections.AlgebraicNumbersImpl)) (v : Fin n → ℂ) :
    MvPolynomial.aeval v (mvPolynomialMvPolynomial_2 hQb i k Ψ) =
      Polynomial.evalEval (v i) (v k) (JInvariantUnlikelyIntersections.C.polynomialInProof_11 JInvariantUnlikelyIntersections.AlgebraicNumbersImpl Ψ) := by
  have key : ((MvPolynomial.aeval v).toRingHom.comp
      (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom
        (MvPolynomial.C.comp (IntermediateField.inclusion hQb).toRingHom) (MvPolynomial.X i))
        (MvPolynomial.X k))) =
      (Polynomial.evalEvalRingHom (v i) (v k)).comp (JInvariantUnlikelyIntersections.C.polynomialInProof_11 JInvariantUnlikelyIntersections.AlgebraicNumbersImpl) := by
    apply Polynomial.ringHom_ext
    · intro q
      have h2 : (((MvPolynomial.aeval v).toRingHom.comp
          (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom
            (MvPolynomial.C.comp (IntermediateField.inclusion hQb).toRingHom) (MvPolynomial.X i))
            (MvPolynomial.X k))).comp Polynomial.C) =
          (((Polynomial.evalEvalRingHom (v i) (v k)).comp (JInvariantUnlikelyIntersections.C.polynomialInProof_11 JInvariantUnlikelyIntersections.AlgebraicNumbersImpl)).comp
            Polynomial.C) := by
        apply Polynomial.ringHom_ext
        · intro c
          simp [JInvariantUnlikelyIntersections.C.polynomialInProof_11]
        · simp [JInvariantUnlikelyIntersections.C.polynomialInProof_11]
      exact RingHom.congr_fun h2 q
    · simp [JInvariantUnlikelyIntersections.C.polynomialInProof_11]
  have := RingHom.congr_fun key Ψ
  simpa [mvPolynomialMvPolynomial_2, Polynomial.coe_evalEvalRingHom] using this

theorem eqZeroOrPosAbsurd_8 (hC3 : JInvariantUnlikelyIntersections.C.fEqFinrank) {mvPolynomialInProof : IntermediateField ℚ ℂ}
    (hQb : algebraicClosure ℚ ℂ ≤ mvPolynomialInProof) {n : ℕ} {ι : Type} [Nonempty ι] (p : ι → Fin n → ℂ)
    (q : Fin n → ℂ)
    (h : ∀ F : MvPolynomial (Fin n) mvPolynomialInProof, (∀ s, MvPolynomial.aeval (p s) F = 0) →
      MvPolynomial.aeval q F = 0)
    (N : ℕ) (i k : Fin n) (hN : ∀ s, DiscriminantCondition N (p s i) (p s k)) : DiscriminantCondition N (q i) (q k) := by
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      exact absurd (hN (Classical.arbitrary ι)) (JInvariantUnlikelyIntersections.notImPosUpperHalfPlane _ _)
    · exact h0
  obtain ⟨r, Ψ, hΨ⟩ := hC3 N hN1
  rw [hΨ]
  intro j
  have := h (mvPolynomialMvPolynomial_2 hQb i k (Ψ j)) (fun s => by rw [mvPolynomialEqPolynomial_26]; exact (hΨ _ _).1 (hN s) j)
  rwa [mvPolynomialEqPolynomial_26] at this

theorem discriminantIdentity_2 {z : ℂ} (h : 0 < z.im) : UnlikelyIntersections.upperHalfPlaneOfComplex z = JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex z := by
  rw [UnlikelyIntersections.upperHalfPlaneOfComplex, dif_pos h, ← JInvariantUnlikelyIntersections.unfoldUpperHalfPlaneEq ⟨z, h⟩]

theorem notUnivIooCarrier_2 : ¬ (Set.univ : Set IooCarrier).Countable := by
  rw [Set.countable_univ_iff]
  intro hc
  have h1 := Cardinal.mk_le_aleph0_iff.2 hc
  rw [Cardinal.mk_Ioo_real (by norm_num : (0 : ℝ) < 1)] at h1
  exact absurd h1 (not_le.2 Cardinal.aleph0_lt_continuum)

theorem detEqAdd_3 (h3bImpl : SubringIooCarrierCondition) (hJImpl : JInvariantUnlikelyIntersections.J.MatrixSubgroupConditionCondition) {f g : IooCarrier → ℂ} (hf : f ∈ subringInProof_2) (hg : g ∈ subringInProof_2)
    (hfi : ∀ s, 0 < (f s).im) (hgi : ∀ s, 0 < (g s).im) (N : ℕ)
    (hN : ∀ s, DiscriminantCondition N (UnlikelyIntersections.upperHalfPlaneOfComplex (f s)) (UnlikelyIntersections.upperHalfPlaneOfComplex (g s))) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ, 0 < M.det ∧
      ∀ s, (M 0 0 : ℂ) * f s + (M 0 1 : ℂ) = g s * ((M 1 0 : ℂ) * f s + (M 1 1 : ℂ)) := by
  classical
  have hex : ∀ s, ∃ M : Matrix (Fin 2) (Fin 2) ℤ, JInvariantUnlikelyIntersections.DetCondition M (f s) (g s) := fun s => by
    obtain ⟨M, -, -, hM⟩ := hJImpl N (f s) (g s) (hfi s) (hgi s)
      (by rw [← discriminantIdentity_2 (hfi s), ← discriminantIdentity_2 (hgi s)]; exact hN s)
    exact ⟨M, hM⟩
  choose Mf hMf using hex
  have hSLeUniv : ∃ M, ¬ {s | Mf s = M}.Countable := by
    by_contra hcon
    push Not at hcon
    apply notUnivIooCarrier_2
    have e : (Set.univ : Set IooCarrier) = ⋃ M, {s | Mf s = M} := by
      ext s
      simp
    rw [e]
    have : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
      inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
    exact Set.countable_iUnion hcon
  obtain ⟨M, hM⟩ := hSLeUniv
  obtain ⟨s0, hs0⟩ : {s | Mf s = M}.Nonempty :=
    Set.nonempty_iff_ne_empty.2 (fun he => hM (he ▸ Set.countable_empty))
  refine ⟨M, ?_, ?_⟩
  · have h0 := (hMf s0).1
    rwa [show Mf s0 = M from hs0] at h0
  · let h : IooCarrier → ℂ := fun s =>
      (M 0 0 : ℂ) * f s + (M 0 1 : ℂ) - g s * ((M 1 0 : ℂ) * f s + (M 1 1 : ℂ))
    have hmem : h ∈ subringInProof_2 :=
      subringInProof_2.sub_mem (subringInProof_2.add_mem (subringInProof_2.mul_mem (algebraMapMembership _) hf) (algebraMapMembership _))
        (subringInProof_2.mul_mem hg (subringInProof_2.add_mem (subringInProof_2.mul_mem (algebraMapMembership _) hf) (algebraMapMembership _)))
    have hz : h = 0 := by
      by_contra hNeInProof
      refine hM (Set.Countable.mono (fun s hs => ?_) (h3bImpl h hmem hNeInProof))
      have hs' : Mf s = M := hs
      have h1 := (hMf s).2
      rw [hs'] at h1
      show h s = 0
      simp only [h]
      rw [h1]
      ring
    intro s
    have h2 := congrFun hz s
    simp only [h, Pi.zero_apply] at h2
    exact sub_eq_zero.1 h2

theorem subringMembership_87 (h4 : MatrixMvPolynomialCondition_3) {f : IooCarrier → ℂ} (hf : f ∈ subringInProof_2) (hfi : ∀ s, 0 < (f s).im) :
    (fun s => UnlikelyIntersections.upperHalfPlaneOfComplex (f s)) ∈ subringInProof_2 := by
  obtain ⟨-, -, hQ, hR, hptImpl, -⟩ := h4 f hf hfi
  have hQ' : (fun s => ModularForm.E₄ (⟨f s, hfi s⟩ : UpperHalfPlane)) ∈ iooCarrier_2 := hQ
  have hR' : (fun s => ModularForm.E₆ (⟨f s, hfi s⟩ : UpperHalfPlane)) ∈ iooCarrier_2 := hR
  obtain ⟨naturalInProof_48, hAevalEqDerivation, hQe⟩ := hQ'
  obtain ⟨FinrankAbsoluteValueCondition, hSubMemIdeal, hEvalGt⟩ := hR'
  have hNeInProof : ∀ s : IooCarrier, naturalInProof_48 s ^ 3 - FinrankAbsoluteValueCondition s ^ 2 ≠ 0 := fun s => by
    have hp := hptImpl s
    simp only at hp
    have e1 : ModularForm.E₄ (⟨f s, hfi s⟩ : UpperHalfPlane) = naturalInProof_48 s := hQe s
    have e2 : ModularForm.E₆ (⟨f s, hfi s⟩ : UpperHalfPlane) = FinrankAbsoluteValueCondition s := hEvalGt s
    rw [← e1, ← e2]
    exact sub_ne_zero.2 hp.2.2.2.1
  change _ ∈ iooCarrier_2
  refine ⟨fun t => 1728 * naturalInProof_48 t ^ 3 / (naturalInProof_48 t ^ 3 - FinrankAbsoluteValueCondition t ^ 2), fun t ht => ?_, fun s => ?_⟩
  · have h1 : AnalyticAt ℝ (fun t => naturalInProof_48 t ^ 3) t := (hAevalEqDerivation t ht).pow 3
    have h2 : AnalyticAt ℝ (fun t => FinrankAbsoluteValueCondition t ^ 2) t := (hSubMemIdeal t ht).pow 2
    exact (analyticAt_const.mul h1).div (h1.sub h2) (hNeInProof ⟨t, ht⟩)
  · have hp := hptImpl s
    simp only [UnlikelyIntersections.jInvariant] at hp
    have e1 : ModularForm.E₄ (⟨f s, hfi s⟩ : UpperHalfPlane) = naturalInProof_48 s := hQe s
    have e2 : ModularForm.E₆ (⟨f s, hfi s⟩ : UpperHalfPlane) = FinrankAbsoluteValueCondition s := hEvalGt s
    show UnlikelyIntersections.upperHalfPlaneOfComplex (f s) = 1728 * naturalInProof_48 s ^ 3 / (naturalInProof_48 s ^ 3 - FinrankAbsoluteValueCondition s ^ 2)
    rw [← hp.2.2.2.2, e1, e2]

theorem encardBound_13 {C F : Type} [Field C] [Field F] [Algebra C F] (A B : Set F)
    (h : ∀ a ∈ A, a ∈ IntermediateField.adjoin C B) : UnlikelyIntersections.setTrdeg C A ≤ B.encard := by
  have h1 := UnlikelyIntersections.S.ERkEqToENatCRankEqTheory.algebraicIndependentMatroid C F A B (fun a ha =>
    isAlgebraic_algebraMap (⟨a, h a ha⟩ : IntermediateField.adjoin C B))
  unfold UnlikelyIntersections.setTrdeg at h1 ⊢
  calc (AlgebraicIndependent.matroid C F).eRk A
      ≤ (AlgebraicIndependent.matroid C F).eRk (A ∪ B) := Matroid.eRk_mono _ Set.subset_union_left
    _ = (AlgebraicIndependent.matroid C F).eRk B := h1
    _ ≤ B.encard := Matroid.eRk_le_encard _ _

theorem cardBound_22 {C F : Type} [Field C] [Field F] [Algebra C F] (A : Set F) :
    UnlikelyIntersections.setTrdeg C A ≤ A.encard := Matroid.eRk_le_encard _ _


def tFImpl (f : IooCarrier → ℂ) : IooCarrier → ℂ := fun s => 2 * Real.pi * Complex.I * f s / 12

def iooCarrier (E : UpperHalfPlane → ℂ) (f : IooCarrier → ℂ) : IooCarrier → ℂ :=
  fun s => if h : 0 < (f s).im then E ⟨f s, h⟩ else 0

theorem difPosGt (E : UpperHalfPlane → ℂ) {f : IooCarrier → ℂ} (hfi : ∀ s, 0 < (f s).im) :
    iooCarrier E f = fun s => E ⟨f s, hfi s⟩ := by
  funext s
  simp only [iooCarrier, dif_pos (hfi s)]

theorem subringEqToM_2 (D0Impl : Derivation ℂ modelInProof_2 modelInProof_2)
    (hDa : ∀ f : subringInProof_2, ∃ g : subringInProof_2, (g : IooCarrier → ℂ) = vandermondeGtDet f ∧
      D0Impl (algebraMap subringInProof_2 modelInProof_2 f) = algebraMap subringInProof_2 modelInProof_2 g) {f : IooCarrier → ℂ} (hf : f ∈ subringInProof_2) :
    vandermondeGtDet f ∈ subringInProof_2 ∧ D0Impl (toM f) = toM (vandermondeGtDet f) := by
  obtain ⟨g, hg1, hg2⟩ := hDa ⟨f, hf⟩
  have hm : vandermondeGtDet f ∈ subringInProof_2 := hg1 ▸ g.2
  refine ⟨hm, ?_⟩
  rw [toMEqAlgebraMap hf, hg2, toMEqAlgebraMap hm]
  congr 1
  exact Subtype.ext hg1

theorem subringEqToM [IsDomain subringInProof_2] (h4 : MatrixMvPolynomialCondition_3) (D0Impl : Derivation ℂ modelInProof_2 modelInProof_2)
    (hDa : ∀ f : subringInProof_2, ∃ g : subringInProof_2, (g : IooCarrier → ℂ) = vandermondeGtDet f ∧
      D0Impl (algebraMap subringInProof_2 modelInProof_2 f) = algebraMap subringInProof_2 modelInProof_2 g) {f : IooCarrier → ℂ} (hf : f ∈ subringInProof_2)
    (hfi : ∀ s, 0 < (f s).im) :
    tFImpl f ∈ subringInProof_2 ∧
    D0Impl (toM (iooCarrier EisensteinSeries.E2 f)) = D0Impl (toM (tFImpl f)) *
      (toM (iooCarrier EisensteinSeries.E2 f) ^ 2 - toM (iooCarrier (⇑ModularForm.E₄) f)) ∧
    D0Impl (toM (iooCarrier (⇑ModularForm.E₄) f)) = D0Impl (toM (tFImpl f)) *
      (4 * (toM (iooCarrier EisensteinSeries.E2 f) * toM (iooCarrier (⇑ModularForm.E₄) f) -
        toM (iooCarrier (⇑ModularForm.E₆) f))) ∧
    D0Impl (toM (iooCarrier (⇑ModularForm.E₆) f)) = D0Impl (toM (tFImpl f)) *
      (6 * (toM (iooCarrier EisensteinSeries.E2 f) * toM (iooCarrier (⇑ModularForm.E₆) f) -
        toM (iooCarrier (⇑ModularForm.E₄) f) ^ 2)) ∧
    toM (iooCarrier (⇑ModularForm.E₄) f) ^ 3 - toM (iooCarrier (⇑ModularForm.E₆) f) ^ 2 ≠ 0 ∧
    toM (fun s => UnlikelyIntersections.upperHalfPlaneOfComplex (f s)) = 1728 * toM (iooCarrier (⇑ModularForm.E₄) f) ^ 3 /
      (toM (iooCarrier (⇑ModularForm.E₄) f) ^ 3 - toM (iooCarrier (⇑ModularForm.E₆) f) ^ 2) := by
  obtain ⟨ht, hP, hQ, hR, hptImpl, -⟩ := h4 f hf hfi
  simp only [difPosGt _ hfi]
  have ht' : tFImpl f ∈ subringInProof_2 := ht
  set t0 : IooCarrier → ℂ := tFImpl f with ht0Impl
  set P0 : IooCarrier → ℂ := fun s => EisensteinSeries.E2 ⟨f s, hfi s⟩ with hP0
  set LatticeSubmoduleCondition : IooCarrier → ℂ := fun s => ModularForm.E₄ (⟨f s, hfi s⟩ : UpperHalfPlane) with hAevalGtElim
  set intermediateFieldFrame : IooCarrier → ℂ := fun s => ModularForm.E₆ (⟨f s, hfi s⟩ : UpperHalfPlane) with hR0Impl
  have hpt' : ∀ s, vandermondeGtDet P0 s = vandermondeGtDet t0 s * (P0 s ^ 2 - LatticeSubmoduleCondition s) ∧
      vandermondeGtDet LatticeSubmoduleCondition s = vandermondeGtDet t0 s * (4 * (P0 s * LatticeSubmoduleCondition s - intermediateFieldFrame s)) ∧
      vandermondeGtDet intermediateFieldFrame s = vandermondeGtDet t0 s * (6 * (P0 s * intermediateFieldFrame s - LatticeSubmoduleCondition s ^ 2)) ∧ LatticeSubmoduleCondition s ^ 3 ≠ intermediateFieldFrame s ^ 2 ∧
      1728 * LatticeSubmoduleCondition s ^ 3 / (LatticeSubmoduleCondition s ^ 3 - intermediateFieldFrame s ^ 2) = UnlikelyIntersections.upperHalfPlaneOfComplex (f s) := fun s => by
    have h := hptImpl s
    simp only [UnlikelyIntersections.jInvariant] at h
    exact h
  obtain ⟨hdt, hDt⟩ := subringEqToM_2 D0Impl hDa ht'
  obtain ⟨hdP, polynomialInProof_117⟩ := subringEqToM_2 D0Impl hDa hP
  obtain ⟨hMvPolynomialIdentity_8, hQMembership_2⟩ := subringEqToM_2 D0Impl hDa hQ
  obtain ⟨hdR, hRMembership⟩ := subringEqToM_2 D0Impl hDa hR
  have ePImpl : vandermondeGtDet P0 = vandermondeGtDet t0 * (P0 ^ 2 - LatticeSubmoduleCondition) := funext fun s => (hpt' s).1
  have eQImpl : vandermondeGtDet LatticeSubmoduleCondition = vandermondeGtDet t0 * ((fun _ => (4 : ℂ)) * (P0 * LatticeSubmoduleCondition - intermediateFieldFrame)) :=
    funext fun s => (hpt' s).2.1
  have eRImpl : vandermondeGtDet intermediateFieldFrame = vandermondeGtDet t0 * ((fun _ => (6 : ℂ)) * (P0 * intermediateFieldFrame - LatticeSubmoduleCondition ^ 2)) :=
    funext fun s => (hpt' s).2.2.1
  have hNeInProof : LatticeSubmoduleCondition ^ 3 - intermediateFieldFrame ^ 2 ≠ 0 := by
    intro h
    have h1 := congrFun h ⟨1 / 2, by norm_num, by norm_num⟩
    exact (hpt' _).2.2.2.1 (sub_eq_zero.1 h1)
  have hj := subringMembership_87 h4 hf hfi
  have hQR : LatticeSubmoduleCondition ^ 3 - intermediateFieldFrame ^ 2 ∈ subringInProof_2 := subringInProof_2.sub_mem (subringInProof_2.pow_mem hQ 3) (subringInProof_2.pow_mem hR 2)
  refine ⟨ht', ?_, ?_, ?_, ?_, ?_⟩
  · rw [polynomialInProof_117, ePImpl, toMIdentity hdt (subringInProof_2.sub_mem (subringInProof_2.pow_mem hP 2) hQ), toMIdentity_4 (subringInProof_2.pow_mem hP 2) hQ,
      toMIdentity_3 hP, hDt]
  · rw [hQMembership_2, eQImpl, toMIdentity hdt (subringInProof_2.mul_mem (algebraMapMembership 4) (subringInProof_2.sub_mem (subringInProof_2.mul_mem hP hQ) hR)),
      toMIdentity (algebraMapMembership 4) (subringInProof_2.sub_mem (subringInProof_2.mul_mem hP hQ) hR), toMEqAlgebraMap_2,
      toMIdentity_4 (subringInProof_2.mul_mem hP hQ) hR, toMIdentity hP hQ, hDt, map_ofNat]
  · rw [hRMembership, eRImpl, toMIdentity hdt (subringInProof_2.mul_mem (algebraMapMembership 6) (subringInProof_2.sub_mem (subringInProof_2.mul_mem hP hR)
      (subringInProof_2.pow_mem hQ 2))), toMIdentity (algebraMapMembership 6) (subringInProof_2.sub_mem (subringInProof_2.mul_mem hP hR) (subringInProof_2.pow_mem hQ 2)),
      toMEqAlgebraMap_2, toMIdentity_4 (subringInProof_2.mul_mem hP hR) (subringInProof_2.pow_mem hQ 2), toMIdentity hP hR, toMIdentity_3 hQ, hDt,
      map_ofNat]
  · rw [← toMIdentity_3 hQ, ← toMIdentity_3 hR, ← toMIdentity_4 (subringInProof_2.pow_mem hQ 3) (subringInProof_2.pow_mem hR 2)]
    intro h
    exact hNeInProof ((toMIff_2 hQR).1 h)
  · have hne' : toM (LatticeSubmoduleCondition ^ 3 - intermediateFieldFrame ^ 2) ≠ 0 := fun h => hNeInProof ((toMIff_2 hQR).1 h)
    rw [← toMIdentity_3 hQ, ← toMIdentity_3 hR, ← toMIdentity_4 (subringInProof_2.pow_mem hQ 3) (subringInProof_2.pow_mem hR 2), eq_div_iff hne',
      ← toMIdentity hj hQR, show (1728 : modelInProof_2) = algebraMap ℂ modelInProof_2 1728 from (map_ofNat _ _).symm,
      ← toMEqAlgebraMap_2, ← toMIdentity (algebraMapMembership _) (subringInProof_2.pow_mem hQ 3),
      toMIff (subringInProof_2.mul_mem hj hQR) (subringInProof_2.mul_mem (algebraMapMembership _) (subringInProof_2.pow_mem hQ 3))]
    funext s
    have h1 := (hpt' s).2.2.2.2
    have h2 : LatticeSubmoduleCondition s ^ 3 - intermediateFieldFrame s ^ 2 ≠ 0 := sub_ne_zero.2 (hpt' s).2.2.2.1
    show UnlikelyIntersections.upperHalfPlaneOfComplex (f s) * (LatticeSubmoduleCondition s ^ 3 - intermediateFieldFrame s ^ 2) = 1728 * LatticeSubmoduleCondition s ^ 3
    rw [← h1, div_mul_cancel₀ _ h2]

section aevalEqZero_7

variable {n : ℕ}

def dualNumberModel_2 (ζ : ℕ → Fin n → IooCarrier → ℂ) (i : Fin n) : UnlikelyIntersections.Z.DualNumberInProof modelInProof_2 :=
  ((fun m => toM (ζ m i) : ℕ → modelInProof_2) : UnlikelyIntersections.Z.DualNumberInProof modelInProof_2)
def dualNumberModel (ζ : ℕ → Fin n → IooCarrier → ℂ) (i : Fin n) : UnlikelyIntersections.Z.DualNumberInProof modelInProof_2 :=
  ((fun m => toM (tFImpl (ζ m i)) : ℕ → modelInProof_2) : UnlikelyIntersections.Z.DualNumberInProof modelInProof_2)
def constInProof_2 (ζ : ℕ → Fin n → IooCarrier → ℂ) (i : Fin n) : UnlikelyIntersections.Z.DualNumberInProof modelInProof_2 :=
  ((fun m => toM (iooCarrier EisensteinSeries.E2 (ζ m i)) : ℕ → modelInProof_2) : UnlikelyIntersections.Z.DualNumberInProof modelInProof_2)
def matrixGeneralLinearGroup_3 (ζ : ℕ → Fin n → IooCarrier → ℂ) (i : Fin n) : UnlikelyIntersections.Z.DualNumberInProof modelInProof_2 :=
  ((fun m => toM (iooCarrier (⇑ModularForm.E₄) (ζ m i)) : ℕ → modelInProof_2) : UnlikelyIntersections.Z.DualNumberInProof modelInProof_2)
def matrixGeneralLinearGroup_2 (ζ : ℕ → Fin n → IooCarrier → ℂ) (i : Fin n) : UnlikelyIntersections.Z.DualNumberInProof modelInProof_2 :=
  ((fun m => toM (iooCarrier (⇑ModularForm.E₆) (ζ m i)) : ℕ → modelInProof_2) : UnlikelyIntersections.Z.DualNumberInProof modelInProof_2)
def mvPolynomialInl_2 (ζ : ℕ → Fin n → IooCarrier → ℂ) (i : Fin n) : UnlikelyIntersections.Z.DualNumberInProof modelInProof_2 :=
  ((fun m => toM (fun s => UnlikelyIntersections.upperHalfPlaneOfComplex (ζ m i s)) : ℕ → modelInProof_2) : UnlikelyIntersections.Z.DualNumberInProof modelInProof_2)

end aevalEqZero_7

theorem notAlgebraicIndependent_14 {C F : Type} [Field C] [Field F] [Algebra C F] (u v : F)
    (h : UnlikelyIntersections.setTrdeg C {u, v} ≤ 1) : ¬ AlgebraicIndependent C ![u, v] := by
  intro hind
  have huv : u ≠ v := by
    intro e
    have h01Impl := hind.injective (show ![u, v] 0 = ![u, v] 1 by simp [e])
    exact absurd h01Impl (by decide)
  have h1 : AlgebraicIndependent C (fun i : (Set.univ : Set (Fin 2)) => ![u, v] i) :=
    hind.comp (fun i : (Set.univ : Set (Fin 2)) => i.1) Subtype.val_injective
  have h2 := (UnlikelyIntersections.S.ERkEqToENatCRankEqTheory.algebraicIndependentIff_3 (C := C) ![u, v] Set.univ).2 h1
  rw [Matroid.comap_indep_iff] at h2
  have e : ![u, v] '' Set.univ = {u, v} := by
    ext y
    simp [eq_comm]
    tauto
  rw [e] at h2
  have h3 := h2.1.eRk_eq_encard
  rw [Set.encard_pair huv] at h3
  unfold UnlikelyIntersections.setTrdeg at h
  rw [h3] at h
  norm_num at h

theorem algebraicIndependentAlgebraMap_3 {C F : Type} [Field C] [Field F] [Algebra C F] (c : C) (hc : c ≠ 0) (u v : F)
    (h : AlgebraicIndependent C ![u, v]) :
    AlgebraicIndependent C ![algebraMap C F c * u, algebraMap C F c * v] := by
  rw [algebraicIndependent_iff] at h ⊢
  intro p hp
  have key : MvPolynomial.aeval ![u, v]
      (MvPolynomial.bind₁ (fun j => MvPolynomial.C c * MvPolynomial.X j) p) = 0 := by
    rw [MvPolynomial.aeval_bind₁]
    have e : (fun i => MvPolynomial.aeval ![u, v] (MvPolynomial.C c * MvPolynomial.X i)) =
        ![algebraMap C F c * u, algebraMap C F c * v] := by
      funext j
      fin_cases j <;> simp
    rw [e]
    exact hp
  have h0 := h _ key
  have e : (fun j : Fin 2 => MvPolynomial.bind₁ (fun j => MvPolynomial.C c⁻¹ * MvPolynomial.X j)
      (MvPolynomial.C c * MvPolynomial.X j)) = MvPolynomial.X := by
    funext j
    rw [map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right, ← mul_assoc,
      ← MvPolynomial.C_mul, mul_inv_cancel₀ hc, MvPolynomial.C_1, one_mul]
  have hp' : p = MvPolynomial.bind₁ (fun j => MvPolynomial.C c⁻¹ * MvPolynomial.X j)
      (MvPolynomial.bind₁ (fun j => MvPolynomial.C c * MvPolynomial.X j) p) := by
    rw [MvPolynomial.bind₁_bind₁, e, MvPolynomial.bind₁_X_left, AlgHom.id_apply]
  rw [hp', h0, map_zero]

theorem mvPolynomialLeSup (S : Finset (Fin 2 →₀ ℕ)) (c : (Fin 2 →₀ ℕ) → ℂ) (j : Fin 2) :
    (∑ s ∈ S, MvPolynomial.monomial s (c s)).degreeOf j ≤ S.sup (fun s => s j) := by
  rw [MvPolynomial.degreeOf_le_iff]
  intro t ht
  have h1 := MvPolynomial.support_sum ht
  rw [Finset.mem_biUnion] at h1
  obtain ⟨s, hs, htsImpl⟩ := h1
  have h2 := MvPolynomial.support_monomial_subset htsImpl
  rw [Finset.mem_singleton] at h2
  subst h2
  exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s j) hs

theorem supportNeMvPolynomial [IsDomain subringInProof_2] (h2InProof_5 : MvPolynomialMonomialCondition) (w : ℕ → Fin 2 → modelInProof_2)
    (G : MvPolynomial (Fin 2) (UnlikelyIntersections.Z.DualNumberInProof ℂ)) (hG : G ≠ 0)
    (h0 : MvPolynomial.eval₂ (dualNumber_9 (algebraMap ℂ modelInProof_2))
      (fun j => ((fun m => w m j : ℕ → modelInProof_2) : UnlikelyIntersections.Z.DualNumberInProof modelInProof_2)) G = 0) :
    ∃ c : (Fin 2 →₀ ℕ) → ℕ → ℂ, ∀ᶠ m in hyp,
      (∑ s ∈ G.support, MvPolynomial.monomial s (c s m)) ≠ 0 ∧
      MvPolynomial.eval₂ (algebraMap ℂ modelInProof_2) (w m)
        (∑ s ∈ G.support, MvPolynomial.monomial s (c s m)) = 0 := by
  have hrep : ∀ g : UnlikelyIntersections.Z.DualNumberInProof ℂ, ∃ f : ℕ → ℂ, ((f : ℕ → ℂ) : UnlikelyIntersections.Z.DualNumberInProof ℂ) = g := fun g =>
    Filter.Germ.inductionOn g (fun f => ⟨f, rfl⟩)
  choose c hc using fun s => hrep (G.coeff s)
  have hMvPolynomialEqZero : (∑ s ∈ G.support, MvPolynomial.monomial s ((c s : ℕ → ℂ) : UnlikelyIntersections.Z.DualNumberInProof ℂ)) = G := by
    simp only [hc]
    exact (MvPolynomial.as_sum G).symm
  obtain ⟨e1, e2⟩ := h2InProof_5 ℂ modelInProof_2 (Fin 2) G.support c w
  have hG' : (∑ s ∈ G.support, MvPolynomial.monomial s ((c s : ℕ → ℂ) : UnlikelyIntersections.Z.DualNumberInProof ℂ)) ≠ 0 := by
    rw [hMvPolynomialEqZero]; exact hG
  have h0Impl : MvPolynomial.eval₂ (dualNumber_9 (algebraMap ℂ modelInProof_2))
      (fun j => ((fun m => w m j : ℕ → modelInProof_2) : UnlikelyIntersections.Z.DualNumberInProof modelInProof_2))
      (∑ s ∈ G.support, MvPolynomial.monomial s ((c s : ℕ → ℂ) : UnlikelyIntersections.Z.DualNumberInProof ℂ)) = 0 := by
    rw [hMvPolynomialEqZero]; exact h0
  exact ⟨c, ((e1.1 hG').and (e2.1 h0Impl)).mono fun m hm => hm⟩

theorem mvPolynomialEqZero_103 {fa fb : IooCarrier → ℂ} (ha : fa ∈ subringInProof_2) (hb : fb ∈ subringInProof_2)
    (P : MvPolynomial (Fin 2) ℂ)
    (h : MvPolynomial.eval₂ (algebraMap ℂ modelInProof_2) ![toM fa, toM fb] P = 0) :
    ∀ s, MvPolynomial.eval ![fa s, fb s] P = 0 := by
  have hf : ∀ j, (![fa, fb] : Fin 2 → IooCarrier → ℂ) j ∈ subringInProof_2 := by
    intro j
    fin_cases j
    exacts [ha, hb]
  obtain ⟨hm, he⟩ := mvPolynomialEqToM P ![fa, fb] hf
  have e1 : (fun j => toM ((![fa, fb] : Fin 2 → IooCarrier → ℂ) j)) = ![toM fa, toM fb] := by
    funext j
    fin_cases j <;> rfl
  rw [e1, h] at he
  have h0 := (toMIff_2 hm).1 he.symm
  intro s
  have h2 : MvPolynomial.eval (fun j => (![fa, fb] : Fin 2 → IooCarrier → ℂ) j s) P = 0 := congrFun h0 s
  have e2 : (fun j => (![fa, fb] : Fin 2 → IooCarrier → ℂ) j s) = ![fa s, fb s] := by
    funext j
    fin_cases j <;> rfl
  rwa [e2] at h2

theorem letIDualNumber_5 [IsDomain subringInProof_2] (matroidInProof_4 : UnlikelyIntersections.RamanujanTrdegSum) (h2b : IsAlgClosedDualNumberCondition) (h2InProof_4 : DerivationAlgebraMapCondition) (h2InProof_5 : MvPolynomialMonomialCondition)
    (h2f : OfFunCondition_4) (lamInProof_81 : IsDomainSubringCondition) (h4 : MatrixMvPolynomialCondition_3) (coefficientNormInProof : LieCastCondition) {n : ℕ} (U : Finset (Fin n)) (hU : U.Nonempty)
    (ζ : ℕ → Fin n → IooCarrier → ℂ)
    (hg : ∀ᶠ m in hyp, ∀ i ∈ U, ζ m i ∈ subringInProof_2 ∧ (∀ s, 0 < (ζ m i s).im) ∧
      ∃ s s', ζ m i s ≠ ζ m i s') :
    letI : Algebra (UnlikelyIntersections.Z.DualNumberInProof ℂ) (UnlikelyIntersections.Z.DualNumberInProof modelInProof_2) := (dualNumber_9 (algebraMap ℂ modelInProof_2)).toAlgebra
    ((U.card : ℕ∞) + 1 ≤ UnlikelyIntersections.setTrdeg (UnlikelyIntersections.Z.DualNumberInProof ℂ) (dualNumberModel ζ '' ↑U) + UnlikelyIntersections.setTrdeg (UnlikelyIntersections.Z.DualNumberInProof ℂ) (mvPolynomialInl_2 ζ '' ↑U)) ∨
      ∃ i ∈ U, ∃ k ∈ U, i ≠ k ∧ ∃ N : ℕ, ∀ᶠ m in hyp, ∀ s,
        DiscriminantCondition N (UnlikelyIntersections.upperHalfPlaneOfComplex (ζ m i s)) (UnlikelyIntersections.upperHalfPlaneOfComplex (ζ m k s)) := by
  letI : Algebra (UnlikelyIntersections.Z.DualNumberInProof ℂ) (UnlikelyIntersections.Z.DualNumberInProof modelInProof_2) := (dualNumber_9 (algebraMap ℂ modelInProof_2)).toAlgebra
  have hDerivationModel : ∃ D : Derivation ℂ modelInProof_2 modelInProof_2, (∀ f : subringInProof_2, ∃ g : subringInProof_2, (g : IooCarrier → ℂ) = vandermondeGtDet f ∧
      D (algebraMap subringInProof_2 modelInProof_2 f) = algebraMap subringInProof_2 modelInProof_2 g) ∧
      ∀ u : modelInProof_2, D u = 0 → ∃ c : ℂ, algebraMap ℂ modelInProof_2 c = u := by
    unfold IsDomainSubringCondition at lamInProof_81
    exact lamInProof_81
  obtain ⟨D0Impl, hDa, hValueEqZero_19⟩ := hDerivationModel
  have hkerImpl : ∀ f : UnlikelyIntersections.Z.DualNumberInProof modelInProof_2, Filter.Germ.map D0Impl f = 0 → ∃ c : UnlikelyIntersections.Z.DualNumberInProof ℂ, algebraMap (UnlikelyIntersections.Z.DualNumberInProof ℂ) (UnlikelyIntersections.Z.DualNumberInProof modelInProof_2) c = f :=
    fun f hf => h2InProof_4 ℂ modelInProof_2 D0Impl hValueEqZero_19 f hf
  haveI : IsAlgClosed (UnlikelyIntersections.Z.DualNumberInProof ℂ) := h2b ℂ
  haveI : CharZero (UnlikelyIntersections.Z.DualNumberInProof ℂ) := by
    letI : Algebra ℂ (UnlikelyIntersections.Z.DualNumberInProof ℂ) := dualNumber_6.toAlgebra
    exact charZero_of_injective_algebraMap dualNumber_6.injective
  have hκ : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hDt : ∀ i : U, Filter.Germ.map D0Impl (dualNumberModel ζ i.1) ≠ 0 := by
    intro i h0
    rw [dualNumberModel, Filter.Germ.map_coe, dualNumberIff] at h0
    obtain ⟨m, hm0, hmgImpl⟩ := (h0.and hg).exists
    obtain ⟨hmem, himImpl, s, s', hss⟩ := hmgImpl i.1 i.2
    have ht := (subringEqToM h4 D0Impl hDa hmem himImpl).1
    have hCastNeZeroDistinct : D0Impl (toM (tFImpl (ζ m i.1))) = 0 := hm0
    obtain ⟨c, hc⟩ := hValueEqZero_19 _ hCastNeZeroDistinct
    rw [← toMEqAlgebraMap_2, toMIff (algebraMapMembership c) ht] at hc
    apply hss
    have e1 := congrFun hc s
    have e2 := congrFun hc s'
    simp only [tFImpl] at e1 e2
    have e3Impl : 2 * (Real.pi : ℂ) * Complex.I * ζ m i.1 s / 12 =
        2 * (Real.pi : ℂ) * Complex.I * ζ m i.1 s' / 12 := e1.symm.trans e2
    rw [div_left_inj' (by norm_num : (12 : ℂ) ≠ 0)] at e3Impl
    exact mul_left_cancel₀ hκ e3Impl
  have hQR : ∀ i : U, matrixGeneralLinearGroup_3 ζ i.1 ^ 3 ≠ matrixGeneralLinearGroup_2 ζ i.1 ^ 2 := by
    intro i h0
    rw [matrixGeneralLinearGroup_3, matrixGeneralLinearGroup_2, ← Filter.Germ.coe_pow, ← Filter.Germ.coe_pow, Filter.Germ.coe_eq] at h0
    obtain ⟨m, hm0, hmgImpl⟩ := (h0.and hg).exists
    obtain ⟨hmem, himImpl, -⟩ := hmgImpl i.1 i.2
    have h1 := (subringEqToM h4 D0Impl hDa hmem himImpl).2.2.2.2.1
    exact h1 (sub_eq_zero.2 hm0)
  have h4Impl : (4 : UnlikelyIntersections.Z.DualNumberInProof modelInProof_2) = ((fun _ => (4 : modelInProof_2) : ℕ → modelInProof_2) : UnlikelyIntersections.Z.DualNumberInProof modelInProof_2) := rfl
  have hMulLeOne_2 : (6 : UnlikelyIntersections.Z.DualNumberInProof modelInProof_2) = ((fun _ => (6 : modelInProof_2) : ℕ → modelInProof_2) : UnlikelyIntersections.Z.DualNumberInProof modelInProof_2) := rfl
  have h1728 : (1728 : UnlikelyIntersections.Z.DualNumberInProof modelInProof_2) = ((fun _ => (1728 : modelInProof_2) : ℕ → modelInProof_2) : UnlikelyIntersections.Z.DualNumberInProof modelInProof_2) := rfl
  have heqs : ∀ i : U, Filter.Germ.map D0Impl (constInProof_2 ζ i.1) =
        Filter.Germ.map D0Impl (dualNumberModel ζ i.1) * (constInProof_2 ζ i.1 ^ 2 - matrixGeneralLinearGroup_3 ζ i.1) ∧
      Filter.Germ.map D0Impl (matrixGeneralLinearGroup_3 ζ i.1) =
        Filter.Germ.map D0Impl (dualNumberModel ζ i.1) * (4 * (constInProof_2 ζ i.1 * matrixGeneralLinearGroup_3 ζ i.1 - matrixGeneralLinearGroup_2 ζ i.1)) ∧
      Filter.Germ.map D0Impl (matrixGeneralLinearGroup_2 ζ i.1) =
        Filter.Germ.map D0Impl (dualNumberModel ζ i.1) * (6 * (constInProof_2 ζ i.1 * matrixGeneralLinearGroup_2 ζ i.1 - matrixGeneralLinearGroup_3 ζ i.1 ^ 2)) := by
    intro i
    simp only [constInProof_2, dualNumberModel, matrixGeneralLinearGroup_3, matrixGeneralLinearGroup_2, Filter.Germ.map_coe, h4Impl, hMulLeOne_2, ← Filter.Germ.coe_pow,
      ← Filter.Germ.coe_sub, ← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
    refine ⟨hg.mono fun m hm => ?_, hg.mono fun m hm => ?_, hg.mono fun m hm => ?_⟩
    · exact (subringEqToM h4 D0Impl hDa (hm i.1 i.2).1 (hm i.1 i.2).2.1).2.1
    · exact (subringEqToM h4 D0Impl hDa (hm i.1 i.2).1 (hm i.1 i.2).2.1).2.2.1
    · exact (subringEqToM h4 D0Impl hDa (hm i.1 i.2).1 (hm i.1 i.2).2.1).2.2.2.1
  have hExpEqTransLe : ∀ i : U, UnlikelyIntersections.jInvariant (fun i : U => matrixGeneralLinearGroup_3 ζ i.1) (fun i : U => matrixGeneralLinearGroup_2 ζ i.1) i = mvPolynomialInl_2 ζ i.1 := by
    intro i
    simp only [UnlikelyIntersections.jInvariant, matrixGeneralLinearGroup_3, matrixGeneralLinearGroup_2, mvPolynomialInl_2, h1728, ← Filter.Germ.coe_pow, ← Filter.Germ.coe_sub,
      ← Filter.Germ.coe_mul, ← Filter.Germ.coe_div, Filter.Germ.coe_eq]
    exact hg.mono fun m hm =>
      ((subringEqToM h4 D0Impl hDa (hm i.1 i.2).1 (hm i.1 i.2).2.1).2.2.2.2.2).symm
  haveI : Nonempty U := ⟨⟨hU.choose, hU.choose_spec⟩⟩
  letI : Module (UnlikelyIntersections.Z.DualNumberInProof ℂ) (UnlikelyIntersections.Z.DualNumberInProof modelInProof_2) := Algebra.toModule
  rcases matroidInProof_4 (UnlikelyIntersections.Z.DualNumberInProof ℂ) (UnlikelyIntersections.Z.DualNumberInProof modelInProof_2)
      { toFun := Filter.Germ.map D0Impl
        map_add' := fun x y => Filter.Germ.inductionOn₂ x y fun f g =>
          congrArg Filter.Germ.ofFun (funext fun m => D0Impl.map_add (f m) (g m))
        map_smul' := fun c x => Filter.Germ.inductionOn₂ c x fun c f =>
          congrArg Filter.Germ.ofFun (funext fun m => by
            show D0Impl (algebraMap ℂ modelInProof_2 (c m) * f m) = algebraMap ℂ modelInProof_2 (c m) * D0Impl (f m)
            rw [← Algebra.smul_def, D0Impl.map_smul, Algebra.smul_def])
        map_one_eq_zero' := congrArg Filter.Germ.ofFun (funext fun _ => D0Impl.map_one_eq_zero)
        leibniz' := fun a b => Filter.Germ.inductionOn₂ a b fun f g =>
          congrArg Filter.Germ.ofFun (funext fun m => D0Impl.leibniz (f m) (g m)) } hkerImpl U (fun i => dualNumberModel ζ i.1) (fun i => constInProof_2 ζ i.1)
      (fun i => matrixGeneralLinearGroup_3 ζ i.1) (fun i => matrixGeneralLinearGroup_2 ζ i.1) hDt hQR heqs with h1 | ⟨i, k, hik, realInProof_70, hrX⟩
  · left
    have e1 : Set.range (fun i : U => dualNumberModel ζ i.1) = dualNumberModel ζ '' ↑U := by
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.1, i.2, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, rfl⟩
    have e2 : Set.range (UnlikelyIntersections.jInvariant (fun i : U => matrixGeneralLinearGroup_3 ζ i.1) (fun i : U => matrixGeneralLinearGroup_2 ζ i.1)) =
        mvPolynomialInl_2 ζ '' ↑U := by
      rw [show UnlikelyIntersections.jInvariant (fun i : U => matrixGeneralLinearGroup_3 ζ i.1) (fun i : U => matrixGeneralLinearGroup_2 ζ i.1) =
        fun i : U => mvPolynomialInl_2 ζ i.1 from funext hExpEqTransLe]
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.1, i.2, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, rfl⟩
    rw [e1, e2, Fintype.card_coe] at h1
    exact h1
  · right
    refine ⟨i.1, i.2, k.1, k.2, fun h => hik (Subtype.ext h), ?_⟩
    rw [hExpEqTransLe, hExpEqTransLe] at hrX
    have hY := notAlgebraicIndependent_14 _ _ hrX
    have submoduleMatrix_216 := notAlgebraicIndependent_14 _ _ realInProof_70
    have hκ' : (dualNumber_6 (2 * Real.pi * Complex.I / 12) : UnlikelyIntersections.Z.DualNumberInProof ℂ) ≠ 0 := by
      rw [map_ne_zero]
      exact div_ne_zero hκ (by norm_num)
    have updateInProof_20 : ∀ j : Fin n, (∀ᶠ m in hyp, ζ m j ∈ subringInProof_2) →
        dualNumberModel ζ j = algebraMap (UnlikelyIntersections.Z.DualNumberInProof ℂ) (UnlikelyIntersections.Z.DualNumberInProof modelInProof_2) (dualNumber_6 (2 * Real.pi * Complex.I / 12)) * dualNumberModel_2 ζ j := by
      intro j hj
      have e : algebraMap (UnlikelyIntersections.Z.DualNumberInProof ℂ) (UnlikelyIntersections.Z.DualNumberInProof modelInProof_2) (dualNumber_6 (2 * Real.pi * Complex.I / 12)) =
          ((fun _ => algebraMap ℂ modelInProof_2 (2 * Real.pi * Complex.I / 12) : ℕ → modelInProof_2) : UnlikelyIntersections.Z.DualNumberInProof modelInProof_2) := rfl
      rw [e, dualNumberModel, dualNumberModel_2, ← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
      refine hj.mono fun m hm => ?_
      show toM (tFImpl (ζ m j)) = algebraMap ℂ modelInProof_2 (2 * Real.pi * Complex.I / 12) * toM (ζ m j)
      rw [← toMEqAlgebraMap_2, ← toMIdentity (algebraMapMembership _) hm]
      congr 1
      funext s
      simp only [tFImpl, Pi.mul_apply]
      ring
    have hi : ∀ᶠ m in hyp, ζ m i.1 ∈ subringInProof_2 := hg.mono fun m hm => (hm i.1 i.2).1
    have hk : ∀ᶠ m in hyp, ζ m k.1 ∈ subringInProof_2 := hg.mono fun m hm => (hm k.1 k.2).1
    have hZImpl : ¬ AlgebraicIndependent (UnlikelyIntersections.Z.DualNumberInProof ℂ) ![dualNumberModel_2 ζ i.1, dualNumberModel_2 ζ k.1] := by
      intro hind
      apply submoduleMatrix_216
      have h5 := algebraicIndependentAlgebraMap_3 _ hκ' _ _ hind
      rwa [← updateInProof_20 i.1 hi, ← updateInProof_20 k.1 hk] at h5
    rw [algebraicIndependent_iff] at hY hZImpl
    push Not at hY hZImpl
    obtain ⟨G, hG0Impl, hDetIdentityDistinct⟩ := hY
    obtain ⟨H, hH0, hAlgebraMapDistinct⟩ := hZImpl
    rw [MvPolynomial.aeval_def] at hG0Impl hH0
    obtain ⟨cG, rangeConst⟩ := supportNeMvPolynomial h2InProof_5 (fun m => ![toM (fun s => UnlikelyIntersections.upperHalfPlaneOfComplex (ζ m i.1 s)),
      toM (fun s => UnlikelyIntersections.upperHalfPlaneOfComplex (ζ m k.1 s))]) G hDetIdentityDistinct (by
        have e : (fun j : Fin 2 => ((fun m => (![toM (fun s => UnlikelyIntersections.upperHalfPlaneOfComplex (ζ m i.1 s)),
            toM (fun s => UnlikelyIntersections.upperHalfPlaneOfComplex (ζ m k.1 s))] : Fin 2 → modelInProof_2) j : ℕ → modelInProof_2) : UnlikelyIntersections.Z.DualNumberInProof modelInProof_2)) =
            ![mvPolynomialInl_2 ζ i.1, mvPolynomialInl_2 ζ k.1] := by
          funext j
          fin_cases j <;> rfl
        rw [e]
        exact hG0Impl)
    obtain ⟨cH, hCLeH⟩ := supportNeMvPolynomial h2InProof_5 (fun m => ![toM (ζ m i.1), toM (ζ m k.1)]) H hAlgebraMapDistinct (by
        have e : (fun j : Fin 2 => ((fun m => (![toM (ζ m i.1), toM (ζ m k.1)] : Fin 2 → modelInProof_2) j :
            ℕ → modelInProof_2) : UnlikelyIntersections.Z.DualNumberInProof modelInProof_2)) = ![dualNumberModel_2 ζ i.1, dualNumberModel_2 ζ k.1] := by
          funext j
          fin_cases j <;> rfl
        rw [e]
        exact hH0)
    have hfin : ∀ᶠ m in hyp, ∃ N : Fin (G.support.sup (fun s => s 1) + 1),
        ∀ s, DiscriminantCondition N.1 (UnlikelyIntersections.upperHalfPlaneOfComplex (ζ m i.1 s)) (UnlikelyIntersections.upperHalfPlaneOfComplex (ζ m k.1 s)) := by
      refine (rangeConst.and (hCLeH.and hg)).mono fun m hm => ?_
      obtain ⟨⟨hCastNonnegIdentity_23, monicInProof_33⟩, ⟨hCoeffZeroDistinct, hCoeffEqZero⟩, hm⟩ := hm
      obtain ⟨hmi, hToM_3, hToM_4⟩ := hm i.1 i.2
      obtain ⟨hmkImpl, hToM_2, hMatrixEqDistBound⟩ := hm k.1 k.2
      obtain ⟨N, hNle, hN⟩ := coefficientNormInProof (ζ m i.1) (ζ m k.1) hmi hmkImpl hToM_3 hToM_2 hToM_4 hMatrixEqDistBound _ _ hCoeffZeroDistinct hCastNonnegIdentity_23
        (mvPolynomialEqZero_103 hmi hmkImpl _ hCoeffEqZero)
        (mvPolynomialEqZero_103 (subringMembership_87 h4 hmi hToM_3) (subringMembership_87 h4 hmkImpl hToM_2) _ monicInProof_33)
      exact ⟨⟨N, Nat.lt_succ_of_le (hNle.trans (mvPolynomialLeSup _ _ 1))⟩, hN⟩
    obtain ⟨N, hN⟩ := evalIdentity_44 h2f hfin
    exact ⟨N.1, hN⟩

theorem algebraMapDistinct_4 {p q : ℤ} {z : ℂ} (hz : 0 < z.im) (h : p ≠ 0 ∨ q ≠ 0) : (p : ℂ) * z + q ≠ 0 := by
  intro h0
  have himImpl : (p : ℝ) * z.im = 0 := by
    have h1 := congrArg Complex.im h0
    simpa using h1
  have hp : p = 0 := by
    rcases mul_eq_zero.1 himImpl with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 hz.ne'
  rcases h with h | h
  · exact h hp
  · subst hp
    simp at h0
    exact h h0

theorem pushNotNe {M : Matrix (Fin 2) (Fin 2) ℤ} (hdetImpl : 0 < M.det) : M 1 0 ≠ 0 ∨ M 1 1 ≠ 0 := by
  by_contra h
  push Not at h
  rw [Matrix.det_fin_two, h.1, h.2] at hdetImpl
  simp at hdetImpl

theorem pushNotNe_3 {M : Matrix (Fin 2) (Fin 2) ℤ} (hdetImpl : 0 < M.det) : -(M 1 0) ≠ 0 ∨ M 0 0 ≠ 0 := by
  by_contra h
  push Not at h
  have h1 : M 1 0 = 0 := neg_eq_zero.1 h.1
  rw [Matrix.det_fin_two, h1, h.2] at hdetImpl
  simp at hdetImpl

theorem iffEqDivIff {f g : IooCarrier → ℂ} (hfi : ∀ s, 0 < (f s).im) (hgi : ∀ s, 0 < (g s).im)
    (M : Matrix (Fin 2) (Fin 2) ℤ) (hdetImpl : 0 < M.det)
    (hrel : ∀ s, (M 0 0 : ℂ) * f s + (M 0 1 : ℂ) = g s * ((M 1 0 : ℂ) * f s + (M 1 1 : ℂ))) :
    (∀ s s', f s = f s') ↔ (∀ s s', g s = g s') := by
  have hg : ∀ s, g s = ((M 0 0 : ℂ) * f s + M 0 1) / ((M 1 0 : ℂ) * f s + M 1 1) := fun s =>
    (eq_div_iff (algebraMapDistinct_4 (hfi s) (pushNotNe hdetImpl))).2 (hrel s).symm
  have hf : ∀ s, f s = ((M 1 1 : ℂ) * g s - M 0 1) / (((-(M 1 0) : ℤ) : ℂ) * g s + M 0 0) :=
    fun s => by
      rw [eq_div_iff (algebraMapDistinct_4 (hgi s) (pushNotNe_3 hdetImpl))]
      push_cast
      linear_combination hrel s
  constructor
  · intro h s s'
    rw [hg s, hg s', h s s']
  · intro h s s'
    rw [hf s, hf s', h s s']

theorem dualNumberIdentity_7 {n : ℕ} (ζ : ℕ → Fin n → IooCarrier → ℂ) (j : Fin n) (hj : ∀ᶠ m in hyp, ζ m j ∈ subringInProof_2) :
    dualNumberModel ζ j = dualNumber_9 (algebraMap ℂ modelInProof_2) (dualNumber_6 (2 * Real.pi * Complex.I / 12)) * dualNumberModel_2 ζ j := by
  have e : dualNumber_9 (algebraMap ℂ modelInProof_2) (dualNumber_6 (2 * Real.pi * Complex.I / 12)) =
      ((fun _ => algebraMap ℂ modelInProof_2 (2 * Real.pi * Complex.I / 12) : ℕ → modelInProof_2) : UnlikelyIntersections.Z.DualNumberInProof modelInProof_2) := rfl
  rw [e, dualNumberModel, dualNumberModel_2, ← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
  refine hj.mono fun m hm => ?_
  show toM (tFImpl (ζ m j)) = algebraMap ℂ modelInProof_2 (2 * Real.pi * Complex.I / 12) * toM (ζ m j)
  rw [← toMEqAlgebraMap_2, ← toMIdentity (algebraMapMembership _) hm]
  congr 1
  funext s
  simp only [tFImpl, Pi.mul_apply]
  ring

theorem letIDualNumber_2 [IsDomain subringInProof_2] {n : ℕ} (ζ : ℕ → Fin n → IooCarrier → ℂ) (i i0 : Fin n)
    (h : ∀ᶠ m in hyp, ζ m i ∈ subringInProof_2 ∧ ζ m i0 ∈ subringInProof_2 ∧ ∃ c : ℂ, ∀ s, ζ m i s - ζ m i0 s = c) :
    letI : Algebra (UnlikelyIntersections.Z.DualNumberInProof ℂ) (UnlikelyIntersections.Z.DualNumberInProof modelInProof_2) := (dualNumber_9 (algebraMap ℂ modelInProof_2)).toAlgebra
    ∀ K : IntermediateField (UnlikelyIntersections.Z.DualNumberInProof ℂ) (UnlikelyIntersections.Z.DualNumberInProof modelInProof_2), dualNumberModel_2 ζ i0 ∈ K → dualNumberModel_2 ζ i ∈ K := by
  letI : Algebra (UnlikelyIntersections.Z.DualNumberInProof ℂ) (UnlikelyIntersections.Z.DualNumberInProof modelInProof_2) := (dualNumber_9 (algebraMap ℂ modelInProof_2)).toAlgebra
  intro K h0
  obtain ⟨cm, hcmImpl⟩ := existsArbitraryMono (Q := fun m (c : ℂ) => ζ m i ∈ subringInProof_2 ∧ ζ m i0 ∈ subringInProof_2 ∧
    ∀ s, ζ m i s - ζ m i0 s = c) (h.mono fun m ⟨h1, h2, c, hc⟩ => ⟨c, h1, h2, hc⟩)
  have e : dualNumberModel_2 ζ i = dualNumberModel_2 ζ i0 + algebraMap (UnlikelyIntersections.Z.DualNumberInProof ℂ) (UnlikelyIntersections.Z.DualNumberInProof modelInProof_2) ((cm : ℕ → ℂ) : UnlikelyIntersections.Z.DualNumberInProof ℂ) := by
    show _ = _ + ((fun m => algebraMap ℂ modelInProof_2 (cm m) : ℕ → modelInProof_2) : UnlikelyIntersections.Z.DualNumberInProof modelInProof_2)
    rw [dualNumberModel_2, dualNumberModel_2, ← Filter.Germ.coe_add, Filter.Germ.coe_eq]
    refine hcmImpl.mono fun m ⟨h1, h2, hc⟩ => ?_
    show toM (ζ m i) = toM (ζ m i0) + algebraMap ℂ modelInProof_2 (cm m)
    rw [← toMEqAlgebraMap_2, ← toMIdentity_2 h2 (algebraMapMembership _), toMIff h1 (subringInProof_2.add_mem h2 (algebraMapMembership _))]
    funext s
    simp only [Pi.add_apply]
    linear_combination hc s
  rw [e]
  exact K.add_mem h0 (K.algebraMap_mem _)

theorem letIDualNumber_3 [IsDomain subringInProof_2] {n : ℕ} (ζ : ℕ → Fin n → IooCarrier → ℂ) (i k : Fin n)
    (h : ∀ᶠ m in hyp, ζ m i ∈ subringInProof_2 ∧ ζ m k ∈ subringInProof_2 ∧ (∀ s, 0 < (ζ m k s).im) ∧
      ∃ g : Matrix (Fin 2) (Fin 2) ℤ, 0 < g.det ∧
        ∀ s, (g 0 0 : ℂ) * ζ m i s + (g 0 1 : ℂ) = ζ m k s * ((g 1 0 : ℂ) * ζ m i s + (g 1 1 : ℂ))) :
    letI : Algebra (UnlikelyIntersections.Z.DualNumberInProof ℂ) (UnlikelyIntersections.Z.DualNumberInProof modelInProof_2) := (dualNumber_9 (algebraMap ℂ modelInProof_2)).toAlgebra
    ∀ K : IntermediateField (UnlikelyIntersections.Z.DualNumberInProof ℂ) (UnlikelyIntersections.Z.DualNumberInProof modelInProof_2), dualNumberModel_2 ζ k ∈ K → dualNumberModel_2 ζ i ∈ K := by
  letI : Algebra (UnlikelyIntersections.Z.DualNumberInProof ℂ) (UnlikelyIntersections.Z.DualNumberInProof modelInProof_2) := (dualNumber_9 (algebraMap ℂ modelInProof_2)).toAlgebra
  intro K hk
  obtain ⟨idealIdentity, hgm⟩ := existsArbitraryMono (Q := fun m (g : Matrix (Fin 2) (Fin 2) ℤ) => ζ m i ∈ subringInProof_2 ∧
    ζ m k ∈ subringInProof_2 ∧ (∀ s, 0 < (ζ m k s).im) ∧ 0 < g.det ∧
      ∀ s, (g 0 0 : ℂ) * ζ m i s + (g 0 1 : ℂ) = ζ m k s * ((g 1 0 : ℂ) * ζ m i s + (g 1 1 : ℂ)))
    (h.mono fun m ⟨h1, h2, h3, g, h4, h5⟩ => ⟨g, h1, h2, h3, h4, h5⟩)
  have hcst : ∀ u : ℕ → ℂ, algebraMap (UnlikelyIntersections.Z.DualNumberInProof ℂ) (UnlikelyIntersections.Z.DualNumberInProof modelInProof_2) ((u : ℕ → ℂ) : UnlikelyIntersections.Z.DualNumberInProof ℂ) =
      ((fun m => algebraMap ℂ modelInProof_2 (u m) : ℕ → modelInProof_2) : UnlikelyIntersections.Z.DualNumberInProof modelInProof_2) := fun u => rfl
  have hden : algebraMap (UnlikelyIntersections.Z.DualNumberInProof ℂ) (UnlikelyIntersections.Z.DualNumberInProof modelInProof_2) ((fun m => (idealIdentity m 0 0 : ℂ) : ℕ → ℂ) : UnlikelyIntersections.Z.DualNumberInProof ℂ) -
      algebraMap (UnlikelyIntersections.Z.DualNumberInProof ℂ) (UnlikelyIntersections.Z.DualNumberInProof modelInProof_2) ((fun m => (idealIdentity m 1 0 : ℂ) : ℕ → ℂ) : UnlikelyIntersections.Z.DualNumberInProof ℂ) * dualNumberModel_2 ζ k ≠ 0 := by
    rw [hcst, hcst, dualNumberModel_2, ← Filter.Germ.coe_mul, ← Filter.Germ.coe_sub]
    intro h0
    rw [dualNumberIff] at h0
    obtain ⟨m, hm0, hm⟩ := (h0.and hgm).exists
    obtain ⟨-, hk', himImpl, hdetImpl, -⟩ := hm
    have hw : algebraMap ℂ subringInProof_2 (idealIdentity m 0 0 : ℂ) - algebraMap ℂ subringInProof_2 (idealIdentity m 1 0 : ℂ) *
        (⟨ζ m k, hk'⟩ : subringInProof_2) ≠ 0 := by
      intro hw0
      have h1 := congrArg (fun w : subringInProof_2 => (w : IooCarrier → ℂ) ⟨1 / 2, by norm_num, by norm_num⟩) hw0
      have h2 : (idealIdentity m 0 0 : ℂ) - (idealIdentity m 1 0 : ℂ) * ζ m k ⟨1 / 2, by norm_num, by norm_num⟩ = 0 := h1
      exact algebraMapDistinct_4 (himImpl _) (pushNotNe_3 hdetImpl) (by push_cast; linear_combination h2)
    apply hw
    apply IsFractionRing.injective subringInProof_2 modelInProof_2
    rw [map_zero, map_sub, map_mul, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, ← toMEqAlgebraMap hk']
    exact hm0
  have hnum : dualNumberModel_2 ζ i * (algebraMap (UnlikelyIntersections.Z.DualNumberInProof ℂ) (UnlikelyIntersections.Z.DualNumberInProof modelInProof_2) ((fun m => (idealIdentity m 0 0 : ℂ) : ℕ → ℂ) : UnlikelyIntersections.Z.DualNumberInProof ℂ) -
      algebraMap (UnlikelyIntersections.Z.DualNumberInProof ℂ) (UnlikelyIntersections.Z.DualNumberInProof modelInProof_2) ((fun m => (idealIdentity m 1 0 : ℂ) : ℕ → ℂ) : UnlikelyIntersections.Z.DualNumberInProof ℂ) * dualNumberModel_2 ζ k) =
      algebraMap (UnlikelyIntersections.Z.DualNumberInProof ℂ) (UnlikelyIntersections.Z.DualNumberInProof modelInProof_2) ((fun m => (idealIdentity m 1 1 : ℂ) : ℕ → ℂ) : UnlikelyIntersections.Z.DualNumberInProof ℂ) * dualNumberModel_2 ζ k -
      algebraMap (UnlikelyIntersections.Z.DualNumberInProof ℂ) (UnlikelyIntersections.Z.DualNumberInProof modelInProof_2) ((fun m => (idealIdentity m 0 1 : ℂ) : ℕ → ℂ) : UnlikelyIntersections.Z.DualNumberInProof ℂ) := by
    rw [hcst, hcst, hcst, hcst, dualNumberModel_2, dualNumberModel_2, ← Filter.Germ.coe_mul, ← Filter.Germ.coe_sub,
      ← Filter.Germ.coe_mul, ← Filter.Germ.coe_mul, ← Filter.Germ.coe_sub, Filter.Germ.coe_eq]
    refine hgm.mono fun m hm => ?_
    obtain ⟨hi, hk', -, -, hrel⟩ := hm
    have hA : (⟨ζ m i, hi⟩ : subringInProof_2) * (algebraMap ℂ subringInProof_2 (idealIdentity m 0 0 : ℂ) -
        algebraMap ℂ subringInProof_2 (idealIdentity m 1 0 : ℂ) * (⟨ζ m k, hk'⟩ : subringInProof_2)) =
        algebraMap ℂ subringInProof_2 (idealIdentity m 1 1 : ℂ) * (⟨ζ m k, hk'⟩ : subringInProof_2) - algebraMap ℂ subringInProof_2 (idealIdentity m 0 1 : ℂ) := by
      apply Subtype.ext
      funext s
      show ζ m i s * ((idealIdentity m 0 0 : ℂ) - (idealIdentity m 1 0 : ℂ) * ζ m k s) =
        (idealIdentity m 1 1 : ℂ) * ζ m k s - (idealIdentity m 0 1 : ℂ)
      linear_combination hrel s
    have hB := congrArg (algebraMap subringInProof_2 modelInProof_2) hA
    simp only [map_mul, map_sub, ← IsScalarTower.algebraMap_apply] at hB
    show toM (ζ m i) * (algebraMap ℂ modelInProof_2 _ - algebraMap ℂ modelInProof_2 _ * toM (ζ m k)) =
      algebraMap ℂ modelInProof_2 _ * toM (ζ m k) - algebraMap ℂ modelInProof_2 _
    rw [toMEqAlgebraMap hi, toMEqAlgebraMap hk']
    exact hB
  rw [(eq_div_iff hden).2 hnum]
  exact K.div_mem (K.sub_mem (K.mul_mem (K.algebraMap_mem _) hk) (K.algebraMap_mem _))
    (K.sub_mem (K.algebraMap_mem _) (K.mul_mem (K.algebraMap_mem _) hk))

def polynomialInProof_3 {n : ℕ} (K0 : IntermediateField ℚ ℂ) (T subgroupEquiv_3 : Finset (Fin n)) (a : Fin n → Fin n)
    (subgroupInProof_8 : Finset (MvPolynomial (Fin n) K0)) (inlInProof : Fin n → ℂ)
    (J T1 I : Finset (Fin n)) (b : Fin n → Fin n) (J' : Finset (Fin n)) (x0 : Fin n → ℂ)
    (ζ : Fin n → IooCarrier → ℂ) : Prop :=
  DepTauCardDepData T subgroupEquiv_3 a inlInProof ∧
  Disjoint T1 J ∧ I ⊆ T1 ∧ I.Nonempty ∧ T1.card + ((J \ subgroupEquiv_3).image a).card ≤ I.card + T.card ∧
  (∀ i, i ∉ J → b i ∈ T1 ∧ ∃ N : ℕ, DiscriminantCondition N (x0 i) (x0 (b i))) ∧
  (∀ G : MvPolynomial (Fin n) K0, MvPolynomial.aeval x0 G = 0 → MvPolynomial.aeval inlInProof G = 0) ∧
  x0 ∈ UnlikelyIntersections.mvPolynomialEval_6 (mvPolynomialInProof_169 subgroupInProof_8) ∧
  (∀ (N : ℕ) (i k : Fin n), DiscriminantCondition N (x0 i) (x0 k) → DiscriminantCondition N (inlInProof i) (inlInProof k)) ∧
  (∀ i, ζ i ∈ subringInProof_2) ∧ (∀ i s, 0 < (ζ i s).im) ∧
  (∀ G : MvPolynomial (Fin n) K0,
    (∀ s, MvPolynomial.aeval (fun i => UnlikelyIntersections.upperHalfPlaneOfComplex (ζ i s)) G = 0) ↔ MvPolynomial.aeval x0 G = 0) ∧
  (∀ i ∈ I, ∃ s s' : IooCarrier, ζ i s ≠ ζ i s') ∧
  (∀ i ∈ I, ∀ i' ∈ I, ∃ c : ℂ, ∀ s, ζ i s - ζ i' s = c) ∧
  (∀ (N : ℕ) (i k : Fin n), DiscriminantCondition N (x0 i) (x0 k) →
    ∀ s, DiscriminantCondition N (UnlikelyIntersections.upperHalfPlaneOfComplex (ζ i s)) (UnlikelyIntersections.upperHalfPlaneOfComplex (ζ k s))) ∧
  (∀ (N : ℕ) (i k : Fin n), (∀ s, DiscriminantCondition N (UnlikelyIntersections.upperHalfPlaneOfComplex (ζ i s)) (UnlikelyIntersections.upperHalfPlaneOfComplex (ζ k s))) →
    DiscriminantCondition N (x0 i) (x0 k)) ∧
  (∀ i ∈ J, ∀ s, UnlikelyIntersections.upperHalfPlaneOfComplex (ζ i s) = inlInProof i) ∧
  (∀ i, i ∈ J' ↔ i ∈ J ∨ ∀ s s' : IooCarrier, ζ i s = ζ i s')


theorem existsIooCarrierPolynomial (hT2Impl : T2Impl) {n : ℕ} (K0 : IntermediateField ℚ ℂ) (T subgroupEquiv_3 : Finset (Fin n))
    (a : Fin n → Fin n) (subgroupInProof_8 : Finset (MvPolynomial (Fin n) K0)) (inlInProof : Fin n → ℂ)
    (z : ℝ → Fin n → ℂ) (hS : DepTauCardDepData T subgroupEquiv_3 a inlInProof) (h3 : IccUnivCondition K0 T subgroupEquiv_3 a (mvPolynomialInProof_169 subgroupInProof_8) z inlInProof) :
    ∃ (J T1 I : Finset (Fin n)) (b : Fin n → Fin n) (J' : Finset (Fin n)) (x0 : Fin n → ℂ)
      (ζ : Fin n → IooCarrier → ℂ), polynomialInProof_3 K0 T subgroupEquiv_3 a subgroupInProof_8 inlInProof J T1 I b J' x0 ζ := by
  classical
  haveI : Nonempty IooCarrier := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  obtain ⟨J, T1, I, x0, -, -, disjointInProof_24, hrel, -, hIT, hIneImpl, hcard, hHcard_11, hInlIdentity_35, hind, halg, hF⟩ := h3
  have hsub : ∀ y, y ∈ ((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ) ∪ (K0 : Set ℂ) ∪
      inlInProof '' (J : Set (Fin n)) → y ∈ intermediateFieldInProof_57 K0 inlInProof J :=
    fun y hy => IntermediateField.subset_adjoin ℚ _ hy
  have hQb : algebraicClosure ℚ ℂ ≤ intermediateFieldInProof_57 K0 inlInProof J := fun y hy => hsub y (Or.inl (Or.inl hy))
  have hK0 : K0 ≤ intermediateFieldInProof_57 K0 inlInProof J := fun y hy => hsub y (Or.inl (Or.inr hy))
  have hxJ : ∀ i ∈ J, inlInProof i ∈ intermediateFieldInProof_57 K0 inlInProof J := fun i hi => hsub _ (Or.inr ⟨i, hi, rfl⟩)
  obtain ⟨ζ, hAlgebraMapEqBy_6, hCircleIdentity, hFMembership, hIntermediateFieldInl, hIntermediateFieldInl_2⟩ := hT2Impl (↥(intermediateFieldInProof_57 K0 inlInProof J)) n x0 I hIneImpl hind halg
  let dualNumber_37 : K0 →+* intermediateFieldInProof_57 K0 inlInProof J := (IntermediateField.inclusion hK0).toRingHom
  have hmapImpl : ∀ (v : Fin n → ℂ) (G : MvPolynomial (Fin n) K0),
      MvPolynomial.aeval v (MvPolynomial.map dualNumber_37 G) = MvPolynomial.aeval v G := by
    intro v G
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    rfl
  choose b hb using hrel
  let b' : Fin n → Fin n := fun i => if h : i ∉ J then b i h else i
  refine ⟨J, T1, I, b', J ∪ Finset.univ.filter (fun i => ∀ s s' : IooCarrier, ζ i s = ζ i s'), x0, ζ,
    hS, disjointInProof_24, hIT, hIneImpl, hcard, ?_, ?_, hHcard_11, ?_, hAlgebraMapEqBy_6, hCircleIdentity, ?_, hIntermediateFieldInl, hIntermediateFieldInl_2, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hbiImpl, N, -, hN⟩ := hb i hi
    have e : b' i = b i hi := dif_pos hi
    rw [e]
    exact ⟨hbiImpl, N, hN⟩
  · intro G hG
    rw [← hmapImpl inlInProof G]
    exact hF _ (by rw [hmapImpl]; exact hG)
  · intro N i k hN
    exact eqZeroOrPosAbsurd_8 JInvariantUnlikelyIntersections.C.addGt_8 hQb (ι := Unit) (fun _ => x0) inlInProof
      (fun F hF0 => hF F (hF0 ())) N i k (fun _ => hN)
  · intro G
    rw [← hmapImpl x0 G]
    simp only [← hmapImpl _ G]
    exact hFMembership _
  · intro N i k hN s
    exact eqZeroOrPosAbsurd_8 JInvariantUnlikelyIntersections.C.addGt_8 hQb (ι := Unit) (fun _ => x0)
      (fun i => UnlikelyIntersections.upperHalfPlaneOfComplex (ζ i s)) (fun F hF0 => (hFMembership F).2 (hF0 ()) s) N i k (fun _ => hN)
  · intro N i k hN
    exact eqZeroOrPosAbsurd_8 JInvariantUnlikelyIntersections.C.addGt_8 hQb (ι := IooCarrier) (fun s i => UnlikelyIntersections.upperHalfPlaneOfComplex (ζ i s)) x0
      (fun F hF0 => (hFMembership F).1 hF0) N i k hN
  · intro i hi s
    let F : MvPolynomial (Fin n) (intermediateFieldInProof_57 K0 inlInProof J) :=
      MvPolynomial.X i - MvPolynomial.C (⟨inlInProof i, hxJ i hi⟩ : intermediateFieldInProof_57 K0 inlInProof J)
    have hc : algebraMap (intermediateFieldInProof_57 K0 inlInProof J) ℂ ⟨inlInProof i, hxJ i hi⟩ = inlInProof i := rfl
    have h0 : MvPolynomial.aeval x0 F = 0 := by
      simp only [F, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, hc, hInlIdentity_35 i hi, sub_self]
    have h1 := (hFMembership F).2 h0 s
    simp only [F, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, hc] at h1
    exact sub_eq_zero.1 h1
  · intro i
    simp

theorem mvPolynomialEqZero_109 {n : ℕ} {K0 : IntermediateField ℚ ℂ}
    (subgroupInProof_8 : Finset (MvPolynomial (Fin n) K0)) (y : Fin n → ℂ) (hy : y ∈ UnlikelyIntersections.mvPolynomialEval_6 (mvPolynomialInProof_169 subgroupInProof_8))
    (G : MvPolynomial (Fin n) K0) (hG : G ∈ Ideal.span (subgroupInProof_8 : Set (MvPolynomial (Fin n) K0))) :
    MvPolynomial.aeval y G = 0 := by
  have hle : Ideal.span (subgroupInProof_8 : Set (MvPolynomial (Fin n) K0)) ≤
      RingHom.ker (MvPolynomial.aeval y).toRingHom := by
    rw [Ideal.span_le]
    intro G' hG'
    rw [SetLike.mem_coe, RingHom.mem_ker]
    have hmem : MvPolynomial.map (algebraMap K0 ℂ) G' ∈ mvPolynomialInProof_169 subgroupInProof_8 := by
      unfold mvPolynomialInProof_169
      convert Finset.mem_image_of_mem (MvPolynomial.map (algebraMap K0 ℂ)) hG'
    have h1 := hy _ hmem
    rw [MvPolynomial.eval_map] at h1
    exact h1
  exact hle hG

theorem addLeUnion {K C F : Type} [Field K] [Field C] [Field F] [Algebra K C] [Algebra C F]
    [Algebra K F] [IsScalarTower K C F] (A B : Set F) (hB : B ⊆ Set.range (algebraMap C F)) :
    UnlikelyIntersections.setTrdeg C A + UnlikelyIntersections.setTrdeg K B ≤ UnlikelyIntersections.setTrdeg K (A ∪ B) := by
  rw [UnlikelyIntersections.S.ERkEqToENatCRankEqTheory.algebraicIndependentMatroid_3 K F A B, add_comm]
  gcongr
  let f : C →+* F := algebraMap C F
  let S : IntermediateField K F :=
    { f.fieldRange with
      algebraMap_mem' := fun k => (RingHom.mem_fieldRange).2
        ⟨algebraMap K C k, (IsScalarTower.algebraMap_apply K C F k).symm⟩ }
  have hle : IntermediateField.adjoin K B ≤ S := IntermediateField.adjoin_le_iff.2 (fun y hy => by
    obtain ⟨c, rfl⟩ := hB hy
    exact (RingHom.mem_fieldRange).2 ⟨c, rfl⟩)
  let e : C ≃+* f.fieldRange := f.rangeRestrictFieldEquiv
  let castAddEqEval : IntermediateField.adjoin K B →+* f.fieldRange :=
    { toFun := fun l => ⟨(l : F), hle l.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI : Algebra (IntermediateField.adjoin K B) C := (e.symm.toRingHom.comp castAddEqEval).toAlgebra
  haveI : IsScalarTower (IntermediateField.adjoin K B) C F :=
    IsScalarTower.of_algebraMap_eq (fun l => by
      show (l : F) = f (e.symm ⟨(l : F), hle l.2⟩)
      have h1 := congrArg Subtype.val (e.apply_symm_apply ⟨(l : F), hle l.2⟩)
      exact h1.symm)
  exact UnlikelyIntersections.S.ERkEqToENatCRankEqTheory.algebraicIndependentMatroid_2 (IntermediateField.adjoin K B) C F A

theorem mvPolynomialIff_40 (h4 : MatrixMvPolynomialCondition_3) {n : ℕ} {K0 : IntermediateField ℚ ℂ} (ζ : Fin n → IooCarrier → ℂ)
    (hA : ∀ i, ζ i ∈ subringInProof_2) (hIm : ∀ i s, 0 < (ζ i s).im) (G : MvPolynomial (Fin n) K0) :
    MvPolynomial.eval₂ (algebraMap ℂ modelInProof_2) (fun i => toM (fun s => UnlikelyIntersections.upperHalfPlaneOfComplex (ζ i s)))
        (MvPolynomial.map (algebraMap K0 ℂ) G) = 0 ↔
      ∀ s, MvPolynomial.aeval (fun i => UnlikelyIntersections.upperHalfPlaneOfComplex (ζ i s)) G = 0 := by
  obtain ⟨hmem, heq⟩ : (fun s => MvPolynomial.eval (fun j => UnlikelyIntersections.upperHalfPlaneOfComplex (ζ j s))
      (MvPolynomial.map (algebraMap K0 ℂ) G)) ∈ subringInProof_2 ∧
      MvPolynomial.eval₂ (algebraMap ℂ modelInProof_2) (fun i => toM (fun s => UnlikelyIntersections.upperHalfPlaneOfComplex (ζ i s)))
        (MvPolynomial.map (algebraMap K0 ℂ) G) =
        toM (fun s => MvPolynomial.eval (fun j => UnlikelyIntersections.upperHalfPlaneOfComplex (ζ j s))
          (MvPolynomial.map (algebraMap K0 ℂ) G)) :=
    mvPolynomialEqToM _ (fun i s => UnlikelyIntersections.upperHalfPlaneOfComplex (ζ i s)) (fun i => subringMembership_87 h4 (hA i) (hIm i))
  rw [heq, toMIff_2 hmem]
  constructor
  · intro h s
    have h1 := congrFun h s
    simpa [MvPolynomial.eval_map, MvPolynomial.aeval_def] using h1
  · intro h
    funext s
    simpa [MvPolynomial.eval_map, MvPolynomial.aeval_def] using h s

theorem cardBound_311 {C F : Type} [Field C] [Field F] [Algebra C F] {n : ℕ} (f : Fin n → F)
    (S : Finset (Fin n)) : UnlikelyIntersections.setTrdeg C (f '' ↑S) ≤ S.card :=
  (cardBound_22 _).trans ((Set.encard_image_le _ _).trans (Set.encard_coe_eq_coe_finsetCard S).le)

theorem IdealConditionSubgroupCondition (h2b : IsAlgClosedDualNumberCondition) (h2InProof_4 : DerivationAlgebraMapCondition) (h2InProof_5 : MvPolynomialMonomialCondition) (h2f : OfFunCondition_4) (h3a : IsDomainSubringCondition_2) (h3bImpl : SubringIooCarrierCondition)
    (lamInProof_81 : IsDomainSubringCondition) (h4 : MatrixMvPolynomialCondition_3) (coefficientNormInProof : LieCastCondition) (hT2Impl : T2Impl) : IntermediateFieldSubgroupEquiv := by
  classical
  intro matroidInProof_4 n polynomialPadicAlgCl_2 K0 hK0 x r hx T subgroupEquiv_3 a subgroupInProof_8 hTr hMvPolynomialEqZero hdata
  haveI : IsDomain subringInProof_2 := h3a
  letI iC : Algebra (UnlikelyIntersections.Z.DualNumberInProof ℂ) (UnlikelyIntersections.Z.DualNumberInProof modelInProof_2) := (dualNumber_9 (algebraMap ℂ modelInProof_2)).toAlgebra
  letI iK : Algebra K0 (UnlikelyIntersections.Z.DualNumberInProof ℂ) := (dualNumber_6.comp (algebraMap K0 ℂ)).toAlgebra
  letI letIDualNumber_6 : Algebra K0 (UnlikelyIntersections.Z.DualNumberInProof modelInProof_2) :=
    ((dualNumber_9 (algebraMap ℂ modelInProof_2)).comp (dualNumber_6.comp (algebraMap K0 ℂ))).toAlgebra
  haveI hOneMulVecIdentity : @IsScalarTower K0 (UnlikelyIntersections.Z.DualNumberInProof ℂ) (UnlikelyIntersections.Z.DualNumberInProof modelInProof_2) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have logHeightLeFinrank : ∀ᶠ m in hyp, ∃ d : Finset (Fin n) × Finset (Fin n) × Finset (Fin n) ×
      (Fin n → Fin n) × Finset (Fin n), ∃ (x0 : Fin n → ℂ) (ζ : Fin n → IooCarrier → ℂ),
        polynomialInProof_3 K0 T subgroupEquiv_3 a subgroupInProof_8 (x m) d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 x0 ζ := by
    refine hdata.mono fun m hm => ?_
    obtain ⟨hS, g, z, -, -, h3⟩ := hm
    obtain ⟨J, T1, I, b, J', x0, ζ, h⟩ := existsIooCarrierPolynomial hT2Impl K0 T subgroupEquiv_3 a subgroupInProof_8 (x m) z hS h3
    exact ⟨(J, T1, I, b, J'), x0, ζ, h⟩
  haveI : Nonempty (Finset (Fin n) × Finset (Fin n) × Finset (Fin n) × (Fin n → Fin n) ×
      Finset (Fin n)) := ⟨(∅, ∅, ∅, id, ∅)⟩
  obtain ⟨⟨J, T1, I, b, J'⟩, hClosedBallIdentity⟩ := evalIdentity_44 h2f logHeightLeFinrank
  obtain ⟨xz, hxz⟩ := existsArbitraryMono (β := (Fin n → ℂ) × (Fin n → IooCarrier → ℂ))
    (Q := fun m p => polynomialInProof_3 K0 T subgroupEquiv_3 a subgroupInProof_8 (x m) J T1 I b J' p.1 p.2)
    (hClosedBallIdentity.mono fun m ⟨x0, ζ, h⟩ => ⟨(x0, ζ), h⟩)
  let x0 : ℕ → Fin n → ℂ := fun m => (xz m).1
  let ζ : ℕ → Fin n → IooCarrier → ℂ := fun m => (xz m).2
  have hP : ∀ᶠ m in hyp, polynomialInProof_3 K0 T subgroupEquiv_3 a subgroupInProof_8 (x m) J T1 I b J' (x0 m) (ζ m) := hxz
  obtain ⟨m0, hm0⟩ := hP.exists
  obtain ⟨-, disjointInProof_24, hIT, hIneImpl, hcard, hbmImpl, -, -, -, -, -, -, isCM_5, -, -, -, -, hMeasurableSetEqInter⟩ := hm0
  have hToM : ∀ i, i ∉ J → b i ∈ T1 := fun i hi => (hbmImpl i hi).1
  have hInlIdentity_15 : ∀ i ∈ J, i ∈ J' := fun i hi => (hMeasurableSetEqInter i).2 (Or.inl hi)
  have hIJ' : ∀ i ∈ I, i ∉ J' := by
    intro i hi hJImpl
    rcases (hMeasurableSetEqInter i).1 hJImpl with h | h
    · exact Finset.disjoint_left.1 disjointInProof_24 (hIT hi) h
    · obtain ⟨s, s', hss⟩ := isCM_5 i hi
      exact hss (h s s')
  have hHasStrictDerivAtSmulIdentity : ∀ i, i ∉ J → ∀ᶠ m in hyp, ζ m i ∈ subringInProof_2 ∧ ζ m (b i) ∈ subringInProof_2 ∧
      (∀ s, 0 < (ζ m i s).im) ∧ (∀ s, 0 < (ζ m (b i) s).im) ∧
      ∃ g : Matrix (Fin 2) (Fin 2) ℤ, 0 < g.det ∧ ∀ s, (g 0 0 : ℂ) * ζ m i s + (g 0 1 : ℂ) =
        ζ m (b i) s * ((g 1 0 : ℂ) * ζ m i s + (g 1 1 : ℂ)) := by
    intro i hi
    refine hP.mono fun m hm => ?_
    obtain ⟨-, -, -, -, -, hVAddEqB, -, -, -, hA, hIm, -, -, -, hfwdImpl, -, -, -⟩ := hm
    obtain ⟨-, N, hN⟩ := hVAddEqB i hi
    exact ⟨hA i, hA (b i), hIm i, hIm (b i), detEqAdd_3 h3bImpl JInvariantUnlikelyIntersections.J.nPosHyNPos (hA i) (hA (b i))
      (hIm i) (hIm (b i)) N (hfwdImpl N i (b i) hN)⟩
  have hByIdentity_584 : ∀ i, i ∉ J → (i ∈ J' ↔ b i ∈ J') := by
    intro i hi
    obtain ⟨m, hm, hmb⟩ := (hP.and (hHasStrictDerivAtSmulIdentity i hi)).exists
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hJ'⟩ := hm
    obtain ⟨-, -, hMatroidIndepIffIdentity, hIk, g, hdetImpl, hrel⟩ := hmb
    have hbiImpl : b i ∉ J := Finset.disjoint_left.1 disjointInProof_24 (hToM i hi)
    rw [hJ', hJ']
    simp only [hi, hbiImpl, false_or]
    exact iffEqDivIff hMatroidIndepIffIdentity hIk g hdetImpl hrel
  obtain ⟨i0, hi0Impl⟩ := hIneImpl
  let U : Finset (Fin n) := J'ᶜ
  have hU : ∀ i, i ∈ U ↔ i ∉ J' := fun i => Finset.mem_compl
  have hUne : U.Nonempty := ⟨i0, (hU i0).2 (hIJ' i0 hi0Impl)⟩
  have hgU : ∀ᶠ m in hyp, ∀ i ∈ U, ζ m i ∈ subringInProof_2 ∧ (∀ s, 0 < (ζ m i s).im) ∧
      ∃ s s', ζ m i s ≠ ζ m i s' := by
    refine hP.mono fun m hm i hi => ?_
    obtain ⟨-, -, -, -, -, -, -, -, -, hA, hIm, -, -, -, -, -, -, hJ'⟩ := hm
    refine ⟨hA i, hIm i, ?_⟩
    by_contra hc
    push Not at hc
    exact (hU i).1 hi ((hJ' i).2 (Or.inr hc))
  rcases letIDualNumber_5 matroidInProof_4 h2b h2InProof_4 h2InProof_5 h2f lamInProof_81 h4 coefficientNormInProof U hUne ζ hgU with h1 | ⟨i, -, k, -, hik, N, hN⟩
  swap
  · exfalso
    obtain ⟨m, ⟨hm, hMatrixBound_9⟩, hnot⟩ := ((hP.and hN).and (hx.2 N i k (Or.inl hik))).exists
    obtain ⟨-, -, -, -, -, -, -, -, h5, -, -, -, -, -, -, hback, -, -⟩ := hm
    exact hnot (h5 N i k (hback N i k hMatrixBound_9))

  let B : Finset (Fin n) := insert i0 (T1 \ (J' ∪ I))
  have hINotMem : ∀ i ∈ T1, i ∉ J' →
      dualNumberModel_2 ζ i ∈ IntermediateField.adjoin (UnlikelyIntersections.Z.DualNumberInProof ℂ) (dualNumberModel_2 ζ '' ↑B) := by
    intro i hi hOrderEmbOfFinMemIdentity
    by_cases hRangeEqMemInsertOfMem : i ∈ I
    · refine letIDualNumber_2 ζ i i0 (hP.mono fun m hm => ?_) _
        (IntermediateField.subset_adjoin _ _ ⟨i0, Finset.mem_insert_self _ _, rfl⟩)
      obtain ⟨-, -, -, -, -, -, -, -, -, hA, -, -, -, hdiff, -, -, -, -⟩ := hm
      exact ⟨hA i, hA i0, hdiff i hRangeEqMemInsertOfMem i0 hi0Impl⟩
    · exact IntermediateField.subset_adjoin _ _
        ⟨i, Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨hi, by simp [hOrderEmbOfFinMemIdentity, hRangeEqMemInsertOfMem]⟩), rfl⟩
  have hZmem : ∀ i ∈ U, dualNumberModel_2 ζ i ∈ IntermediateField.adjoin (UnlikelyIntersections.Z.DualNumberInProof ℂ) (dualNumberModel_2 ζ '' ↑B) := by
    intro i hiU
    have hOrderEmbOfFinMemIdentity := (hU i).1 hiU
    by_cases hiTImpl : i ∈ T1
    · exact hINotMem i hiTImpl hOrderEmbOfFinMemIdentity
    · have hIMemRange : i ∉ J := fun h => hOrderEmbOfFinMemIdentity (hInlIdentity_15 i h)
      have hk := hINotMem (b i) (hToM i hIMemRange) (fun h => hOrderEmbOfFinMemIdentity ((hByIdentity_584 i hIMemRange).2 h))
      exact letIDualNumber_3 ζ i (b i) ((hHasStrictDerivAtSmulIdentity i hIMemRange).mono fun m hm =>
        ⟨hm.1, hm.2.1, hm.2.2.2.1, hm.2.2.2.2⟩) _ hk
  have hDualNumberEqBy : UnlikelyIntersections.setTrdeg (UnlikelyIntersections.Z.DualNumberInProof ℂ) (dualNumberModel ζ '' ↑U) ≤ B.card := by
    refine (encardBound_13 (dualNumberModel ζ '' ↑U) (dualNumberModel_2 ζ '' ↑B) ?_).trans
      ((Set.encard_image_le (dualNumberModel_2 ζ) (↑B : Set (Fin n))).trans
        (Set.encard_coe_eq_coe_finsetCard B).le)
    rintro y ⟨i, hi, rfl⟩
    rw [dualNumberIdentity_7 ζ i (hP.mono fun m hm => hm.2.2.2.2.2.2.2.2.2.1 i)]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (hZmem i hi)
  have hClosedBallMembership : ∀ G : MvPolynomial (Fin n) K0, MvPolynomial.aeval (dualNumber_8 x) G = 0 ↔
      ∀ᶠ m in hyp, MvPolynomial.aeval (x m) G = 0 := by
    intro G
    rw [MvPolynomial.aeval_def, show algebraMap K0 (UnlikelyIntersections.Z.DualNumberInProof ℂ) = dualNumber_6.comp (algebraMap K0 ℂ) from rfl,
      ← MvPolynomial.eval₂_map, show dualNumber_8 x = fun j => ((fun m => x m j : ℕ → ℂ) : UnlikelyIntersections.Z.DualNumberInProof ℂ) from rfl,
      mvPolynomialEqFilter_2 _ (RingHom.id ℂ) dualNumber_6 (fun _ => rfl) x, dualNumberIff]
    simp only [MvPolynomial.eval₂_map, RingHom.id_comp, MvPolynomial.aeval_def]
  have hY0Impl : ∀ G : MvPolynomial (Fin n) K0, MvPolynomial.aeval (mvPolynomialInl_2 ζ) G = 0 ↔
      ∀ᶠ m in hyp, MvPolynomial.aeval (x0 m) G = 0 := by
    intro G
    rw [MvPolynomial.aeval_def, show algebraMap K0 (UnlikelyIntersections.Z.DualNumberInProof modelInProof_2) =
        ((dualNumber_9 (algebraMap ℂ modelInProof_2)).comp dualNumber_6).comp (algebraMap K0 ℂ) from rfl,
      ← MvPolynomial.eval₂_map, show mvPolynomialInl_2 ζ = fun i =>
        ((fun m => toM (fun s => UnlikelyIntersections.upperHalfPlaneOfComplex (ζ m i s)) : ℕ → modelInProof_2) : UnlikelyIntersections.Z.DualNumberInProof modelInProof_2) from rfl,
      mvPolynomialEqFilter_2 _ (algebraMap ℂ modelInProof_2) ((dualNumber_9 (algebraMap ℂ modelInProof_2)).comp dualNumber_6) (fun _ => rfl),
      dualNumberIff]
    constructor
    · intro h
      refine (h.and hP).mono fun m hm => ?_
      obtain ⟨hm, hSubringGtMvPolynomial⟩ := hm
      obtain ⟨-, -, -, -, -, -, -, -, -, hA, hIm, hFactorialBoundIdentity, -, -, -, -, -, -⟩ := hSubringGtMvPolynomial
      exact (hFactorialBoundIdentity G).1 ((mvPolynomialIff_40 h4 (ζ m) hA hIm G).1 hm)
    · intro h
      refine (h.and hP).mono fun m hm => ?_
      obtain ⟨hm, hSubringGtMvPolynomial⟩ := hm
      obtain ⟨-, -, -, -, -, -, -, -, -, hA, hIm, hFactorialBoundIdentity, -, -, -, -, -, -⟩ := hSubringGtMvPolynomial
      exact (mvPolynomialIff_40 h4 (ζ m) hA hIm G).2 ((hFactorialBoundIdentity G).2 hm)
  have hidImpl : ∀ G : MvPolynomial (Fin n) K0, MvPolynomial.aeval (mvPolynomialInl_2 ζ) G = 0 ↔
      MvPolynomial.aeval (dualNumber_8 x) G = 0 := by
    intro G
    rw [hY0Impl, hClosedBallMembership]
    constructor
    · intro h
      exact (h.and hP).mono fun m hm => hm.2.2.2.2.2.2.2.1 G hm.1
    · intro h
      have hG : G ∈ Ideal.span (subgroupInProof_8 : Set (MvPolynomial (Fin n) K0)) := (hMvPolynomialEqZero G).1 h
      exact hP.mono fun m hm => mvPolynomialEqZero_109 subgroupInProof_8 (x0 m) hm.2.2.2.2.2.2.2.1 G hG
  have matroidInProof_5 := UnlikelyIntersections.S.ERkEqToENatCRankEqTheory.algebraicIndependentMatroid_4 K0 (UnlikelyIntersections.Z.DualNumberInProof modelInProof_2) (UnlikelyIntersections.Z.DualNumberInProof ℂ) (Fin n) (mvPolynomialInl_2 ζ) (dualNumber_8 x) hidImpl
  have hB : mvPolynomialInl_2 ζ '' ↑J' ⊆ Set.range (algebraMap (UnlikelyIntersections.Z.DualNumberInProof ℂ) (UnlikelyIntersections.Z.DualNumberInProof modelInProof_2)) := by
    rintro y ⟨i, hi, rfl⟩
    refine ⟨((fun m => UnlikelyIntersections.upperHalfPlaneOfComplex (ζ m i ⟨1 / 2, by norm_num, by norm_num⟩) : ℕ → ℂ) : UnlikelyIntersections.Z.DualNumberInProof ℂ), ?_⟩
    show ((fun m => algebraMap ℂ modelInProof_2 (UnlikelyIntersections.upperHalfPlaneOfComplex (ζ m i ⟨1 / 2, by norm_num, by norm_num⟩)) :
      ℕ → modelInProof_2) : UnlikelyIntersections.Z.DualNumberInProof modelInProof_2) = mvPolynomialInl_2 ζ i
    rw [mvPolynomialInl_2, Filter.Germ.coe_eq]
    refine hP.mono fun m hm => ?_
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hJx, hJ'⟩ := hm
    have hconst : (fun s => UnlikelyIntersections.upperHalfPlaneOfComplex (ζ m i s)) =
        fun _ => UnlikelyIntersections.upperHalfPlaneOfComplex (ζ m i ⟨1 / 2, by norm_num, by norm_num⟩) := by
      funext s
      rcases (hJ' i).1 hi with hJImpl | hc
      · rw [hJx i hJImpl s, hJx i hJImpl]
      · rw [hc s]
    show algebraMap ℂ modelInProof_2 _ = toM _
    rw [hconst, toMEqAlgebraMap_2]
  have hunion : mvPolynomialInl_2 ζ '' ↑U ∪ mvPolynomialInl_2 ζ '' ↑J' = mvPolynomialInl_2 ζ '' Set.univ := by
    rw [← Set.image_union]
    congr 1
    ext i
    by_cases h : i ∈ J' <;> simp [U]
  have hDualNumberIdentity_3 := addLeUnion (K := K0) (C := UnlikelyIntersections.Z.DualNumberInProof ℂ) (F := UnlikelyIntersections.Z.DualNumberInProof modelInProof_2) (mvPolynomialInl_2 ζ '' ↑U) (mvPolynomialInl_2 ζ '' ↑J') hB
  rw [hunion] at hDualNumberIdentity_3

  let e := J'.orderEmbOfFin rfl
  let x' : ℕ → Fin J'.card → ℂ := fun m i => x m (e i)
  have hlt : J'.card < n := by
    have h1 : J' ≠ Finset.univ := fun h => hIJ' i0 hi0Impl (h ▸ Finset.mem_univ i0)
    simpa using (Finset.card_lt_iff_ne_univ J').2 h1
  have hpre : ∀ j ∈ J', ∃ j' : Fin J'.card, e j' = j := fun j hj => by
    have h1 : j ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hj
    exact h1
  have hCLeH_2 : RangeCondition_4 K0 x' (((J \ subgroupEquiv_3).image a).card + (T1 ∩ J').card) 0 := by
    unfold RangeCondition_4
    refine ⟨hP.mono fun m hm => ⟨?_, by simp⟩, fun N i' k' h => hx.2 N (e i') (e k') ?_⟩
    · obtain ⟨hS, -, -, -, -, hVAddEqB, -, -, h5, -, -, -, -, -, -, -, -, -⟩ := hm
      let AddSubgroupMatrixWIdentityData : Finset (Fin n) := ((J \ subgroupEquiv_3).image a).image
        (fun k => if h : ∃ i ∈ J \ subgroupEquiv_3, a i = k then h.choose else k) ∪ (T1 ∩ J')
      show ∃ T'' : Finset (Fin J'.card), T''.card ≤ _ ∧ ∀ i, _
      refine ⟨Finset.univ.filter (fun i' => e i' ∈ AddSubgroupMatrixWIdentityData), ?_, fun i' => ?_⟩
      · calc (Finset.univ.filter (fun i' => e i' ∈ AddSubgroupMatrixWIdentityData)).card ≤ AddSubgroupMatrixWIdentityData.card :=
              Finset.card_le_card_of_injOn e (by intro i' hi'; exact (Finset.mem_filter.1 hi').2)
                e.injective.injOn
          _ ≤ _ := (Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _)
      · have hOrderEmbOfFinMemIdentity : e i' ∈ J' := Finset.orderEmbOfFin_mem J' rfl i'
        by_cases hIMemRange : e i' ∈ J
        · by_cases elimCond_2 : e i' ∈ subgroupEquiv_3
          · left
            exact ⟨x m (e i'), (hS.1 (e i')).1 elimCond_2, fun y hy => by
              rw [Set.mem_singleton_iff] at hy
              subst hy
              rfl⟩
          · right
            have hex : ∃ i ∈ J \ subgroupEquiv_3, a i = a (e i') := ⟨e i', Finset.mem_sdiff.2 ⟨hIMemRange, elimCond_2⟩, rfl⟩
            obtain ⟨hc1, hc2Impl⟩ := hex.choose_spec
            obtain ⟨j'', hHyDistinct⟩ := hpre _ (hInlIdentity_15 _ (Finset.mem_sdiff.1 hc1).1)
            refine ⟨j'', Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · rw [hHyDistinct]
              apply Finset.mem_union_left
              rw [Finset.mem_image]
              exact ⟨a (e i'), Finset.mem_image_of_mem _ (Finset.mem_sdiff.2 ⟨hIMemRange, elimCond_2⟩), dif_pos hex⟩
            · obtain ⟨-, -, submoduleMatrix, hN1⟩ := hS.2.2.2 (e i') elimCond_2
              obtain ⟨-, -, N2, hN2⟩ := hS.2.2.2 _ (Finset.mem_sdiff.1 hc1).2
              rw [hc2Impl] at hN2
              obtain ⟨K, hK⟩ := JInvariantUnlikelyIntersections.J.hyNPos_7 N2 submoduleMatrix _ _ _ (JInvariantUnlikelyIntersections.J.hyNPos_2 _ _ _ hN2) hN1
              refine ⟨K, fun y hy => ?_⟩
              rw [Set.mem_singleton_iff] at hy
              subst hy
              show DiscriminantCondition K (x m (e j'')) (x m (e i'))
              rw [hHyDistinct]
              exact hK
        · right
          have hbiImpl := (hByIdentity_584 (e i') hIMemRange).1 hOrderEmbOfFinMemIdentity
          obtain ⟨j'', hHyDistinct⟩ := hpre _ hbiImpl
          refine ⟨j'', Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [hHyDistinct]
            exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hToM _ hIMemRange, hbiImpl⟩)
          · obtain ⟨-, N, hN⟩ := hVAddEqB (e i') hIMemRange
            refine ⟨N, fun y hy => ?_⟩
            rw [Set.mem_singleton_iff] at hy
            subst hy
            show DiscriminantCondition N (x m (e j'')) (x m (e i'))
            rw [hHyDistinct]
            exact JInvariantUnlikelyIntersections.J.hyNPos_2 _ _ _ (h5 N _ _ hN)
    · rcases h with h | h
      · exact Or.inl (e.injective.ne h)
      · exact Or.inr h
  have hCardIdentity_182 := polynomialPadicAlgCl_2 J'.card hlt K0 hK0 x' _ 0 hCLeH_2
  have hrange : Set.range (dualNumber_8 x') = dualNumber_8 x '' ↑J' := by
    rw [show dualNumber_8 x' = dualNumber_8 x ∘ e from rfl, Set.range_comp, Finset.range_orderEmbOfFin]
  have hv' : letIDualNumber K0 (Set.range (dualNumber_8 x')) = UnlikelyIntersections.setTrdeg K0 (mvPolynomialInl_2 ζ '' ↑J') := by
    rw [hrange, matroidInProof_5]
    rfl
  have hvImpl : letIDualNumber K0 (Set.range (dualNumber_8 x)) = UnlikelyIntersections.setTrdeg K0 (mvPolynomialInl_2 ζ '' Set.univ) := by
    rw [← Set.image_univ, matroidInProof_5]
    rfl
  rw [hvImpl]
  rw [hv'] at hCardIdentity_182
  have hHahnSeriesIdentity : UnlikelyIntersections.setTrdeg (UnlikelyIntersections.Z.DualNumberInProof ℂ) (mvPolynomialInl_2 ζ '' ↑U) ≤ U.card := cardBound_311 _ _
  have hOneIdentity_12 : UnlikelyIntersections.setTrdeg K0 (mvPolynomialInl_2 ζ '' ↑J') ≤ J'.card := cardBound_311 _ _
  have hLamIdentity_3 : UnlikelyIntersections.setTrdeg K0 (mvPolynomialInl_2 ζ '' Set.univ) ≤ n := by
    rw [← Finset.coe_univ]
    exact (cardBound_311 _ _).trans (by simp)
  have hUc : U.card = n - J'.card := by simp [U, Finset.card_compl]
  have hIdealEqBy_2 : J'.card ≤ n := by simpa using Finset.card_le_univ J'
  have hBc : B.card ≤ (T1 \ (J' ∪ I)).card + 1 := Finset.card_insert_le _ _
  have hsplit : (T1 \ (J' ∪ I)).card + (T1 ∩ (J' ∪ I)).card = T1.card :=
    Finset.card_sdiff_add_card_inter _ _
  have hdisj : Disjoint (T1 ∩ J') I :=
    Finset.disjoint_left.2 (fun i hi hRangeEqMemInsertOfMem => hIJ' i hRangeEqMemInsertOfMem (Finset.mem_inter.1 hi).2)
  have hsub : (T1 ∩ J') ∪ I ⊆ T1 ∩ (J' ∪ I) := by
    intro i hi
    rcases Finset.mem_union.1 hi with h | h
    · exact Finset.mem_inter.2 ⟨(Finset.mem_inter.1 h).1,
        Finset.mem_union_left _ (Finset.mem_inter.1 h).2⟩
    · exact Finset.mem_inter.2 ⟨hIT h, Finset.mem_union_right _ h⟩
  have hCardEqBy_37 : (T1 ∩ J').card + I.card ≤ (T1 ∩ (J' ∪ I)).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  generalize UnlikelyIntersections.setTrdeg (UnlikelyIntersections.Z.DualNumberInProof ℂ) (dualNumberModel ζ '' ↑U) = spanInsert at h1 hDualNumberEqBy
  generalize UnlikelyIntersections.setTrdeg (UnlikelyIntersections.Z.DualNumberInProof ℂ) (mvPolynomialInl_2 ζ '' ↑U) = yR at h1 hDualNumberIdentity_3 hHahnSeriesIdentity
  generalize UnlikelyIntersections.setTrdeg K0 (mvPolynomialInl_2 ζ '' ↑J') = toMInProof at hDualNumberIdentity_3 hCardIdentity_182 hOneIdentity_12
  generalize UnlikelyIntersections.setTrdeg K0 (mvPolynomialInl_2 ζ '' Set.univ) = dfInProof at hDualNumberIdentity_3 hLamIdentity_3 ⊢
  lift spanInsert to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) hDualNumberEqBy
  lift yR to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) hHahnSeriesIdentity
  lift toMInProof to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) hOneIdentity_12
  lift dfInProof to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) hLamIdentity_3
  norm_cast at h1 hDualNumberEqBy hDualNumberIdentity_3 hCardIdentity_182 ⊢
  omega

end

end UnlikelyIntersections.Z.CardLtIffNeUnivCardSdiffAddCardTheory
