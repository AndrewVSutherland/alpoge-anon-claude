import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
import P.EffectiveFunctionFields.DivisorialForms.DegreeOfLeE
import P.EffectiveFunctionFields.DivisorialForms.TraceMemAdjoin
import P.EffectiveFunctionFields.DivisorialForms.IntermediateFieldIdentity
import P.EffectiveFunctionFields.DivisorialForms.SystemValuation

noncomputable section

namespace Arithmetic.MilnorWood.Cone

open MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm TupleHeightInequality
open MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm TupleHeightInequality

namespace charZeroRingHom

variable (Q : System)

theorem aevalIdentity_27 {σ K L : Type} [Field K] [Field L] (ρ : K →+* L) (y : σ → K)
    (P : MvPolynomial σ ℤ) : aeval (ρ ∘ y) P = ρ (aeval y P) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem evalIffIdentity_22 {K L : Type} [Field K] [Field L] (ρ : K →+* L) (μ : K) (y : Fin Q.N → K) :
    ρ ∘ Q.evalIff μ y = Q.evalIff (ρ μ) (ρ ∘ y) := by
  funext p
  simp only [Function.comp_apply, System.evalIff, map_mul, map_zpow₀]

theorem evalIffEqY {L : Type} [Field L] {μ : L} (hμ : μ ≠ 0) (y : Fin Q.N → L) :
    Q.evalIff μ (Q.evalIff μ⁻¹ y) = y := by
  funext p
  simp only [System.evalIff]
  rw [← mul_assoc, ← mul_zpow, mul_inv_cancel₀ hμ, one_zpow, one_mul]

theorem evalIffEqY_2 {L : Type} [Field L] {μ : L} (hμ : μ ≠ 0) (y : Fin Q.N → L) :
    Q.evalIff μ⁻¹ (Q.evalIff μ y) = y := by
  funext p
  simp only [System.evalIff]
  rw [← mul_assoc, ← mul_zpow, inv_mul_cancel₀ hμ, one_zpow, one_mul]

theorem isPoint {K L : Type} [Field K] [Field L] (ρ : K →+* L) (x : Fin Q.N → K)
    (hx : Q.IsPointInProof x) : Q.IsPointInProof (ρ ∘ x) := by
  obtain ⟨h1, l, h2⟩ := hx
  refine ⟨fun i => by rw [aevalIdentity_27, h1 i, map_zero], l, ?_⟩
  rw [aevalIdentity_27]
  exact (map_ne_zero ρ).mpr h2

theorem formsMembership {K L : Type} [Field K] [Field L] (ρ : K →+* L) (y : Fin Q.N → K)
    (z : Fin Q.r × (Fin Q.N → K)) (hz : z ∈ Q.formsImpl y) :
    (z.1, ρ ∘ z.2) ∈ Q.formsImpl (ρ ∘ y) := by
  rw [System.formsImpl, Set.mem_ofPred_eq] at hz ⊢
  obtain ⟨b, hb⟩ := hz
  refine ⟨ρ ∘ b, fun i => ?_⟩
  have e : Sum.elim (ρ ∘ y) (Sum.elim (ρ ∘ z.2) (ρ ∘ b)) =
      ρ ∘ Sum.elim y (Sum.elim z.2 b) := by
    funext t
    rcases t with t | t | t <;> rfl
  show aeval (Sum.elim (ρ ∘ y) (Sum.elim (ρ ∘ z.2) (ρ ∘ b))) (Q.bindEqAdd z.1 i) = 0
  rw [e, aevalIdentity_27, hb i, map_zero]

theorem formsEqEvalIff {K L : Type} [Field K] [CharZero K] [Field L] (ρ : K →+* L)
    (x : Fin Q.N → K) (μ : L) (hQ : Q.ModelCondition) (hx : Q.IsPointInProof x) (hμ : μ ≠ 0)
    (hs : Q.LowOrbitRangeActionData x) :
    Q.formsImpl (Q.evalIff μ (ρ ∘ x)) = (fun z => (z.1, Q.evalIff μ (ρ ∘ z.2))) '' Q.formsImpl x := by
  have : CharZero L := (RingHom.charZero_iff ρ.injective).mp inferInstance
  have aevalInProof_83 : Q.IsPointInProof (ρ ∘ x) := isPoint Q ρ x hx
  have hp := (hQ.point L (ρ ∘ x) aevalInProof_83).2.2.2
  ext z
  constructor
  · intro hz
    have h1 := ((hQ.point L _ (hp μ hμ).1).2.2.2 μ⁻¹ (inv_ne_zero hμ)).2 z hz
    rw [evalIffEqY_2 Q hμ] at h1
    obtain ⟨z', hz', e⟩ := hs L ρ _ h1
    refine ⟨z', hz', ?_⟩
    rw [Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    show (z'.1, Q.evalIff μ (ρ ∘ z'.2)) = z
    rw [← e1, ← e2, evalIffEqY Q hμ]
  · rintro ⟨z', hz', rfl⟩
    have h2 := (hp μ hμ).2 (z'.1, ρ ∘ z'.2) (formsMembership Q ρ x z' hz')
    dsimp only at h2 ⊢
    exact h2

theorem evalIffIdentity_9 {K L : Type} [Field K] [Field L] (ρ : K →+* L) (x : Fin Q.N → K) (μ : L)
    (hQ : Q.ModelCondition) (p : Fin Q.N) : Q.pow (Q.evalIff μ (ρ ∘ x)) p = μ ^ Q.W * ρ (Q.pow x p) := by
  unfold System.pow System.evalIff
  split_ifs with h
  · obtain ⟨t, ht⟩ : ∃ t : ℕ, Q.wt p = t :=
      ⟨(Q.wt p).toNat, (Int.toNat_of_nonneg h.le).symm⟩
    have hdvd : t ∣ Q.W := by
      have := hQ.weights.2.1 p h.ne'
      rw [ht] at this
      exact Int.natCast_dvd_natCast.mp this
    rw [ht, Int.toNat_natCast, zpow_natCast, mul_pow, ← pow_mul, Nat.mul_div_cancel' hdvd,
      Function.comp_apply, map_pow]
  · simp

theorem belowEvalIff {K L : Type} [Field K] [CharZero K] [Field L] (ρ : K →+* L)
    (x : Fin Q.N → K) (μ : L) (hQ : Q.ModelCondition) (hx : Q.IsPointInProof x) (hμ : μ ≠ 0) (hs : Q.LowOrbitRangeActionData x)
    (O : ValuationSubring L) (a : K) (hb : Q.BelowInProof x (O.comap ρ) a) :
    Q.BelowInProof (Q.evalIff μ (ρ ∘ x)) O (μ * ρ a) := by
  intro z hz
  rw [formsEqEvalIff Q ρ x μ hQ hx hμ hs] at hz
  obtain ⟨z', hz', rfl⟩ := hz
  obtain ⟨p, hp, hle⟩ := hb z' hz'
  refine ⟨p, hp, ?_⟩
  obtain ⟨c, hc⟩ := (ValuationSubring.valuation_le_iff _ _ _).mp hle
  refine (ValuationSubring.valuation_le_iff _ _ _).mpr
    ⟨⟨ρ c, ValuationSubring.mem_comap.mp c.2⟩, ?_⟩
  show ρ c * (Q.evalIff μ (ρ ∘ z'.2) p) = (μ * ρ a) ^ Q.wt p
  simp only [System.evalIff, Function.comp_apply]
  rw [mul_zpow, ← map_zpow₀ ρ, ← hc, map_mul]
  ring

end charZeroRingHom

theorem charZeroRingHom : ScaleAlgebraMapCondition := by
  intro Q K L _ _ _ ρ x μ hQ hx hμ
  have : CharZero L := (RingHom.charZero_iff ρ.injective).mp inferInstance
  have aevalInProof_83 := charZeroRingHom.isPoint Q ρ x hx
  refine ⟨((hQ.point L _ aevalInProof_83).2.2.2 μ hμ).1, charZeroRingHom.evalIffIdentity_9 Q ρ x μ hQ,
    fun hs => ⟨?_,
    charZeroRingHom.formsEqEvalIff Q ρ x μ hQ hx hμ hs,
    fun O a hb => charZeroRingHom.belowEvalIff Q ρ x μ hQ hx hμ hs O a hb⟩⟩
  intro L' _ ρ' z hz
  have e : ρ' ∘ Q.evalIff μ (ρ ∘ x) = Q.evalIff (ρ' μ) ((ρ'.comp ρ) ∘ x) := by
    rw [charZeroRingHom.evalIffIdentity_22]
    rfl
  rw [e, charZeroRingHom.formsEqEvalIff Q (ρ'.comp ρ) x (ρ' μ) hQ hx ((map_ne_zero ρ').mpr hμ) hs]
    at hz
  obtain ⟨z', hz', rfl⟩ := hz
  refine ⟨(z'.1, Q.evalIff μ (ρ ∘ z'.2)), ?_, ?_⟩
  · rw [charZeroRingHom.formsEqEvalIff Q ρ x μ hQ hx hμ hs]
    exact ⟨z', hz', rfl⟩
  · show (z'.1, Q.evalIff (ρ' μ) ((ρ'.comp ρ) ∘ z'.2)) =
      (z'.1, ρ' ∘ Q.evalIff μ (ρ ∘ z'.2))
    rw [charZeroRingHom.evalIffIdentity_22]
    rfl

end Arithmetic.MilnorWood.Cone
