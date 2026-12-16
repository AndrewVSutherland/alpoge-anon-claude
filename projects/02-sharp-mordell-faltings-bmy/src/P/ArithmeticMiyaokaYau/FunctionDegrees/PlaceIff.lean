import P.ArithmeticMiyaokaYau.FunctionDegrees.ValuationIdentity
import P.ArithmeticMiyaokaYau.FunctionDegrees.IffLeRflSubmodule

noncomputable section
namespace Arithmetic.EffectiveFormImpl.MaxDefFrameTheory
open FunctionFieldCurves MaxDefZifyTheory
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IrreducibleSubmoduleCondition k K] (L : CardInjectiveSupportMonomialPrimes)
include L

theorem withZeroExpLeExpLe {E E' : EqnLocallyOpensToBaseData k K} (h : ∀ P, E P ≤ E' P) : pImpl k E ≤ pImpl k E' := by
  intro f hf
  rw [L.placeCondition k K] at hf ⊢
  exact fun P => leTransInProof L (hf P) (by linarith [h P])

theorem finrankBound_88 {E E' : EqnLocallyOpensToBaseData k K} (h : pImpl k E ≤ pImpl k E') :
    Module.finrank k (pImpl k E) ≤ Module.finrank k (pImpl k E') := by
  haveI := L.ratFunc_5 k K E'
  exact LinearMap.finrank_le_finrank_of_injective (f := Submodule.inclusion h)
    (Submodule.inclusion_injective h)

theorem submoduleIdentity_252 : pImpl k (0 : EqnLocallyOpensToBaseData k K) = Submodule.span k {1} := by
  ext f
  rw [L.placeCondition k K, Submodule.mem_span_singleton]
  constructor
  · intro h
    obtain ⟨c, hc⟩ := L.ratFunc_15 k K f fun P => by simpa using h P
    exact ⟨c, by rw [hc, Algebra.algebraMap_eq_smul_one]⟩
  · rintro ⟨c, rfl⟩ P
    rw [← Algebra.algebraMap_eq_smul_one]
    simpa using algebraMapInProof_4 L P c

theorem finrankEqOne_2 : Module.finrank k (pImpl k (0 : EqnLocallyOpensToBaseData k K)) = 1 := by
  rw [submoduleIdentity_252 L]; exact finrank_span_singleton one_ne_zero

theorem existsPadicAlgClPolynomial : Nonempty (Frame k K) := by
  obtain ⟨x, hx, _⟩ := (inferInstance : IrreducibleSubmoduleCondition k K).heightOneSpectrumEqAsIdeal
  have notBallCountable : ∀ c : k, x ≠ algebraMap k K c := fun c h => hx (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := L.frameCondition k K x notBallCountable
  exact ⟨⟨x, D, hD⟩⟩

theorem finrankEqGenus_5 (X : Frame k K) : Module.finrank k (X.R 1 0) = genusImpl k K := by
  have h := L.saturationInProof k K X X.K
  rw [sub_self, finrankEqOne_2 L, L.ratFunc_7 k K X] at h
  show Module.finrank k (pImpl k ((1 : ℤ) • X.K + 0)) = genusImpl k K
  rw [one_smul, add_zero]
  omega

theorem xEqY_56 (X Y : Frame k K) (h : X.x = Y.x) : X = Y := by
  have hD := L.derivationCondition k K X.D Y.D X.x X.hD
  rw [h, Y.hD, one_smul] at hD
  obtain ⟨x1, D1, h1⟩ := X
  obtain ⟨x2Impl, D2, h2⟩ := Y
  simp only at h hD
  subst h; subst hD; rfl

theorem genusIff (P : PlaceImpl k K) :
    ∃ f : K, toNatInProof k f ≤ genusImpl k K + 1 ∧ ∀ Q : PlaceImpl k K, Q.oneLeFinrank 1 f ↔ Q = P := by
  obtain ⟨X⟩ := existsPadicAlgClPolynomial (k := k) (K := K) L
  let E : EqnLocallyOpensToBaseData k K := Finsupp.single P ((genusImpl k K : ℤ) + 1)
  have hdegImpl : E.asIdealEqP = (genusImpl k K : ℤ) + 1 := by
    simp only [E, EqnLocallyOpensToBaseData.asIdealEqP]; rw [Finsupp.sum_single_index rfl]
  have hCardLeR := L.saturationInProof k K X E
  rw [hdegImpl] at hCardLeR
  have hnot : ¬ pImpl k E ≤ Submodule.span k {1} := by
    intro hle
    have h1 := finrankBound_88 (k := k) (K := K) L (E := E) (E' := 0)
      (by rwa [submoduleIdentity_252 (k := k) (K := K) L])
    rw [finrankEqOne_2 (k := k) (K := K) L] at h1
    omega
  obtain ⟨h, hh, hn⟩ := SetLike.not_le_iff_exists.mp hnot
  have listHeightLog : h ≠ 0 := by rintro rfl; exact hn (Submodule.zero_mem _)
  have hreg : ∀ Q, Q ≠ P → 0 ≤ Q.valuationIdentity h := by
    intro Q hQ
    have := (L.placeCondition k K E h).mp hh Q
    rcases this with h1 | h1
    · exact absurd h1 listHeightLog
    simpa [E, Finsupp.single_apply, hQ, Ne.symm hQ] using h1
  have valuationWithZero_4 : P.valuationIdentity h < 0 := by
    by_contra hc
    push_neg at hc
    obtain ⟨c, hc'⟩ := L.ratFunc_15 k K h fun Q => by
      by_cases hQ : Q = P
      · rw [hQ]; exact Or.inr hc
      · exact Or.inr (hreg Q hQ)
    apply hn
    rw [hc', Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self 1)
  refine ⟨h⁻¹, ?_, fun Q => ?_⟩
  · rw [invZeroSupportEq L]
    refine (iffLeRflSubmodule L h (genusImpl k K + 1)).mpr ⟨E, ?_, ?_, hh⟩
    · rw [Finsupp.le_def]; intro Q
      simp only [E, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply]
      split_ifs <;> omega
    · rw [hdegImpl]; push_cast; exact le_refl _
  · rw [valuationIdentityIff_8 L (inv_ne_zero listHeightLog), orderIdentity L listHeightLog]
    constructor
    · intro h1
      by_contra hQ
      have := hreg Q hQ
      omega
    · rintro rfl; omega

theorem genusEqOne (P : PlaceImpl k K) : ∃ u : K, toNatInProof k u ≤ 2 * genusImpl k K + 1 ∧ P.valuationIdentity u = 1 := by
  haveI : Infinite (PlaceImpl k K) := L.ratFunc_8 k K
  obtain ⟨Q, hQ⟩ := exists_ne P
  let E' : EqnLocallyOpensToBaseData k K := Finsupp.single Q (2 * (genusImpl k K : ℤ) + 1)
  let E : EqnLocallyOpensToBaseData k K := E' - Finsupp.single P 1
  have numInProof_6 : E P = -1 := by simp [E, E', Finsupp.single_apply, hQ]
  have hOneLeMul_5 : ∀ R, E R ≤ E' R := by
    intro R
    have : 0 ≤ Finsupp.single P (1 : ℤ) R := by
      rw [Finsupp.single_apply]; split_ifs <;> norm_num
    simp only [E, Finsupp.sub_apply]; linarith
  have coeffInProof_54 : E'.asIdealEqP = 2 * (genusImpl k K : ℤ) + 1 := by
    simp only [E', EqnLocallyOpensToBaseData.asIdealEqP]; rw [Finsupp.sum_single_index rfl]
  have hdegImpl : E.asIdealEqP = 2 * (genusImpl k K : ℤ) := by
    simp only [E, EqnLocallyOpensToBaseData.asIdealEqP]
    rw [Finsupp.sum_sub_index (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
      Finsupp.sum_single_index rfl]
    ring
  have hnb := L.ratFunc_14 k K E P (by rw [hdegImpl])
  have hnot : ¬ pImpl k E ≤ pImpl k (E - Finsupp.single P 1) := by
    intro hle; have := finrankBound_88 L hle; omega
  obtain ⟨u, hu, hn⟩ := SetLike.not_le_iff_exists.mp hnot
  have hu0 : u ≠ 0 := by rintro rfl; exact hn (Submodule.zero_mem _)
  have h1 : 1 ≤ P.valuationIdentity u := by
    rcases (L.placeCondition k K E u).mp hu P with h | h
    · exact absurd h hu0
    rw [numInProof_6] at h; omega
  have h2 : P.valuationIdentity u < 2 := by
    by_contra hc
    push_neg at hc
    apply hn
    rw [L.placeCondition k K]
    intro R
    by_cases hR : R = P
    · rw [hR]; right
      rw [Finsupp.sub_apply, Finsupp.single_apply, if_pos rfl, numInProof_6]; omega
    · have := (L.placeCondition k K E u).mp hu R
      rw [Finsupp.sub_apply, Finsupp.single_apply, if_neg (Ne.symm hR), sub_zero]
      exact this
  refine ⟨u, ?_, by omega⟩
  refine (iffLeRflSubmodule L u _).mpr ⟨E', ?_, ?_, withZeroExpLeExpLe L hOneLeMul_5 hu⟩
  · rw [Finsupp.le_def]; intro R
    simp only [E', Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply]
    split_ifs <;> omega
  · rw [coeffInProof_54]; push_cast; exact le_refl _

theorem placeIff_2 (X : Frame k K) (w : ℕ) (φ : K) :
    φ ∈ X.R w 0 ↔ ∀ P : PlaceImpl k K, ∃ u : K, P.valuationIdentity u = 1 ∧ P.oneLeFinrank 0 (φ / X.D u ^ w) := by
  have key : ∀ (P : PlaceImpl k K) (u : K), P.valuationIdentity u = 1 →
      (P.oneLeFinrank (-((w : ℤ) * X.K P)) φ ↔ P.oneLeFinrank 0 (φ / X.D u ^ w)) := by
    intro P u hu
    obtain ⟨AddSubgroupCondition, hValuationEqOne⟩ := L.frameCondition k K u (zNeAlgebraMap L hu)
    have hsplit : X.D X.x = X.D u * AddSubgroupCondition X.x := by
      have h := L.derivationCondition k K AddSubgroupCondition X.D u hValuationEqOne
      conv_lhs => rw [h]
      rw [Derivation.smul_apply, smul_eq_mul]
    rw [X.hD] at hsplit
    have hNeInProof : X.D u ≠ 0 := left_ne_zero_of_mul_eq_one hsplit.symm
    have hK := L.ratFunc_9 k K X P u hu
    by_cases h0 : φ = 0
    · subst h0; simp [PlaceImpl.oneLeFinrank]
    rw [valuationIdentityIff_8 L h0, valuationIdentityIff_8 L (div_ne_zero h0 (pow_ne_zero _ hNeInProof)),
      valuationIdentityIdentity_2 L h0 (pow_ne_zero _ hNeInProof), orderIdentity_3 L hNeInProof, hK]
    simp only [mul_neg, neg_neg]
    constructor <;> intro h <;> linarith
  show φ ∈ pImpl k ((w : ℤ) • X.K + 0) ↔ _
  rw [L.placeCondition k K]
  constructor
  · intro h P
    obtain ⟨u, hu⟩ := L.ratFunc_3 k K P
    exact ⟨u, hu, (key P u hu).mp (by simpa using h P)⟩
  · intro h P
    obtain ⟨u, hu, h1⟩ := h P
    simpa using (key P u hu).mpr h1

end Arithmetic.EffectiveFormImpl.MaxDefFrameTheory
