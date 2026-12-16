module
public import P.EffectiveFunctionFields.EffectiveCommutativeAlgebra.EtaleCoordinates
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Mono

@[expose] public section

noncomputable section
namespace Arithmetic.EffectiveAlgebra
namespace EqnsTotalDegreeOneTheory

open Arithmetic.V.EffectiveForm Arithmetic.MonomialOneOneEqXAsSumSupportTheory
open scoped Nat

section Main

theorem mvPolynomialNeZero_79 {G G' : ℕ → ℕ} (hL : Lift G G') (hN : MvPolynomialCardCondition_17 G) {g : ℕ} {τ κ : Type} [Fintype
    τ]
    [Fintype κ] (f : κ → MvPolynomial τ ℤ) (hc : Fintype.card τ + Fintype.card κ ≤ G^[6] g)
    (hb : ∀ j, Bounded (G^[6] g) (f j)) (hz : ∀ x : τ → ℂ, ∃ j,
        MvPolynomial.aeval x (f j) ≠ 0) {k : Type}
    [Field k] (hk : ((G' g)! : k) ≠ 0) (y : τ → k) : ∃ j, MvPolynomial.aeval y (f j) ≠ 0 := by
  by_contra hy
  push Not at hy
  have hmem := hN (G^[6] g) τ κ f hc hb hz
  have hkerImpl : Ideal.span (Set.range f) ≤ RingHom.ker (MvPolynomial.aeval y).toRingHom :=
    Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hy j)
  have h0 : ((G (G^[6] g))! : k) = 0 := by
    have := hkerImpl hmem
    rw [RingHom.mem_ker] at this
    simpa using this
  have hle : G (G^[6] g) ≤ G' g := Lift.le hL (i := 7) (Function.iterate_succ_apply' G 6 g).symm.le
      (by norm_num)
  obtain ⟨c, hc'⟩ := Nat.factorial_dvd_factorial hle
  exact hk (by rw [hc', Nat.cast_mul, h0, zero_mul])

theorem powLeLog {G : ℕ → ℕ} (hG : ValuationCondition G) {g c a b : ℕ} (hc : c ≤ g) (ha : a ≤ g) (hb : b ≤ g) :
    a * ((g + 1) * g + 1) ^ c + b * ((g + 1) * g + 1) ^ c + 1 + ((g + 1) * 2 ^ g +
      (1 + a * ((g + 1) * g + 1) ^ c) * (1 + b * ((g + 1) * g + 1) ^ c) + 1) ≤ G^[6] g ∧ g + 2 ≤
          G^[6] g := by
  generalize hM : ((g + 1) * g + 1) ^ c = M
  have h0 : (g + 1) * g + 1 ≤ G^[1] g := by
    rw [Function.iterate_one]
    refine le_trans ?_ ((Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ g + 2)).trans (hG.2 g))
    nlinarith
  have hM2 : M ≤ G^[2] g := hM ▸ ValuationCondition.derivIdealSheafIterate_pow_le hG h0 (hc.trans (ValuationCondition.bLePow hG 1 g))
  have hg2 : g ≤ G^[2] g := ValuationCondition.bLePow hG 2 g
  have hGLeM : g * M ≤ G^[3] g := ValuationCondition.mulLeMax hG hg2 hM2
  have h1 : 1 ≤ G^[3] g := le_trans (by norm_num) (ValuationCondition.up hG (ValuationCondition.powBoundInProof_7 hG g) (by norm_num
      : 2 ≤ 3))
  have hPowEqValuationCondition : 1 + g * M ≤ G^[4] g := ValuationCondition.add_memInProof hG h1 hGLeM
  have hsq : (1 + g * M) * (1 + g * M) ≤ G^[5] g := ValuationCondition.mulLeMax hG hPowEqValuationCondition hPowEqValuationCondition
  have h2g : 2 ^ g ≤ G^[1] g := ValuationCondition.powLeExp hG (i := 0) le_rfl
  have hg1 : g + 1 ≤ G^[1] g := by rw [Function.iterate_one]; have := ValuationCondition.addBound_4 hG g; omega
  have hP : (g + 1) * 2 ^ g ≤ G^[2] g := ValuationCondition.mulLeMax hG hg1 h2g
  have hab : (1 + a * M) * (1 + b * M) ≤ (1 + g * M) * (1 + g * M) :=
    Nat.mul_le_mul (by nlinarith) (by nlinarith)
  have haM : a * M ≤ g * M := Nat.mul_le_mul_right _ ha
  have hbMImpl : b * M ≤ g * M := Nat.mul_le_mul_right _ hb
  have h10Impl : 10 ≤ G^[5] g := le_trans (by norm_num) (ValuationCondition.up hG (ValuationCondition.powBoundInProof_7 hG g) (by
      norm_num : 2 ≤ 5))
  have hPowEqPowMul : 10 * G^[5] g ≤ G^[6] g := ValuationCondition.mulLeMax hG h10Impl le_rfl
  have e1 : g * M ≤ G^[5] g := ValuationCondition.up hG hGLeM (by norm_num)
  have e2 : (g + 1) * 2 ^ g ≤ G^[5] g := ValuationCondition.up hG hP (by norm_num)
  have e3Impl : g ≤ G^[5] g := ValuationCondition.up hG hg2 (by norm_num)
  constructor <;> linarith

theorem specLeTotalDegree {σ : Type*} {k : Type*} [Field k] (ω : k) (P : MvPolynomial (Option σ)
    ℤ) :
    (spec σ ω P).totalDegree ≤ P.totalDegree := by
  refine mvPolynomialTotalDegree_4.mvPolynomialLeSupport _ (fun o => ?_) (fun c => ?_) P
  · cases o with
    | none => exact (MvPolynomial.totalDegree_C ω).le.trans (Nat.zero_le _)
    | some s => exact (MvPolynomial.totalDegree_X s).le
  · rw [eq_intCast, show ((c : MvPolynomial σ k)) = MvPolynomial.C (c : k) by simp,
      MvPolynomial.totalDegree_C]

theorem natDegreeNatDegreeMap {G G' : ℕ → ℕ} (hL : Lift G G') (hN : MvPolynomialCardCondition_17 G) {g : ℕ} {σ : Type}
    [Fintype σ]
    {Φ : Polynomial ℤ} {W : Polynomial (MvPolynomial (Option σ) ℤ)} (hσ : Fintype.card σ ≤ g)
    (hNatDegreeLeG : Φ.natDegree ≤ g) (coeffInProof_58 : ∀ i,
        (Φ.coeff i).natAbs ≤ 2 ^ g) (maximalIdealValuation_2 : W.Monic) (hsizeInProof_2 : NatDegreeBoundedDegreeCondition g W)
    (hC : ∀ ω : ℂ, Polynomial.aeval ω Φ = 0 → Irreducible (W.map (spec σ ω)))
    {k : Type} [Field k] {ω : k} (hk : ((G' g)! : k) ≠ 0) (hPolynomialEqZero_5 : Polynomial.aeval ω Φ = 0)
    {A B : Polynomial (MvPolynomial σ k)} (hA : A.Monic) (hB : B.Monic) (hAB : A * B = W.map (spec
        σ ω))
    (hshapeImpl : (0 < A.natDegree ∧ 0 < B.natDegree) ∨ A.natDegree + B.natDegree = 0)
    (hAD : ∀ j, (A.coeff j).totalDegree ≤ (g + 1) * g) (hBD : ∀ j,
        (B.coeff j).totalDegree ≤ (g + 1) * g) :
    False := by
  classical
  have hab : A.natDegree + B.natDegree = W.natDegree := by
    rw [← maximalIdealValuation_2.natDegree_map (spec σ ω), ← hAB, hA.natDegree_mul hB]
  have hTotalDegreeLeG := hsizeInProof_2.1
  have hagImpl : A.natDegree ≤ g := by omega
  have hbg : B.natDegree ≤ g := by omega
  let y : EqnsCarrier σ ((g + 1) * g) A.natDegree B.natDegree → k := fun u => match u with
    | none => ω
    | some (Sum.inl (j, e)) => (A.coeff j).coeff (mono e)
    | some (Sum.inr (j, e)) => (B.coeff j).coeff (mono e)
  have uInProof_2 : ∀ x, MvPolynomial.aeval y (eqns Φ W x) = 0 := by
    refine (mvPolynomialIffPolynomial Φ W y).2 ⟨hPolynomialEqZero_5, ?_⟩
    rw [← hAB]
    exact congrArg₂ (· * ·) (xEqGenericPoint hA hAD) (xEqGenericPoint hB hBD)
  have hz : ∀ x : EqnsCarrier σ ((g + 1) * g) A.natDegree B.natDegree → ℂ,
      ∃ j, MvPolynomial.aeval x (eqns Φ W j) ≠ 0 := by
    intro x
    by_contra hx
    push Not at hx
    obtain ⟨polynomialAeval_27, hWx⟩ := (mvPolynomialIffPolynomial Φ W x).1 hx
    obtain ⟨hgA, hdA⟩ := specIdentityEqD (D := (g + 1) * g) A.natDegree fun j e => x (some (Sum.inl
        (j, e)))
    obtain ⟨hgB, hdB⟩ := specIdentityEqD (D := (g + 1) * g) B.natDegree fun j e => x (some (Sum.inr
        (j, e)))
    exact notIrreducible_2 hgA hgB hWx.symm (by rw [hdA, hdB]; exact hshapeImpl) (hC _ polynomialAeval_27)
  obtain ⟨hs1, hs2Impl⟩ := powLeLog hL.1 hσ hagImpl hbg
  have hW2Impl : (W.natDegree + 1) * 2 ^ g ≤ (g + 1) * 2 ^ g := Nat.mul_le_mul_right _ (by omega)
  have hb : ∀ j, Bounded (G^[6] g) (eqns Φ W j) := fun j => by
    obtain ⟨h1, h2⟩ := eqnsInProof_2 (D := (g + 1) * g) (a := A.natDegree) (b := B.natDegree) Φ W
        hsizeInProof_2 hNatDegreeLeG coeffInProof_58 j
    refine ⟨h1.trans hs2Impl, h2.trans (le_trans ?_ Nat.lt_two_pow_self.le)⟩
    linarith [Nat.zero_le (A.natDegree * ((g + 1) * g + 1) ^ Fintype.card σ),
      Nat.zero_le (B.natDegree * ((g + 1) * g + 1) ^ Fintype.card σ)]
  have hcard : Fintype.card (EqnsCarrier σ ((g + 1) * g) A.natDegree B.natDegree) +
      Fintype.card (Option (supportSigma_2 (D := (g + 1) * g) (a := A.natDegree) (b := B.natDegree)
          W)) ≤ G^[6] g := by
    have h1 := supportSigma (D := (g + 1) * g) (a := A.natDegree) (b := B.natDegree) W
    have h2 := supportCoeffNatAbs (D := (g + 1) * g) (a := A.natDegree) (b := B.natDegree) W hsizeInProof_2
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fun,
      Fintype.card_coe]
    linarith [Nat.zero_le (A.natDegree * ((g + 1) * g + 1) ^ Fintype.card σ),
      Nat.zero_le (B.natDegree * ((g + 1) * g + 1) ^ Fintype.card σ)]
  obtain ⟨j, hj⟩ := mvPolynomialNeZero_79 hL hN (eqns Φ W) hcard hb hz hk y
  exact hj (uInProof_2 j)

end Main

end EqnsTotalDegreeOneTheory

open EqnsTotalDegreeOneTheory in
theorem specMonic : LiftCondition_159 := by
  intro G G' hL hN g σ _ Φ W hσ hNatDegreeLeG coeffInProof_58 maximalIdealValuation_2 hsizeInProof_2 hC k _ ω hk hPolynomialEqZero_5
  classical
  by_contra hirr
  have hSubmoduleEqValuationSubring : (W.map (spec σ ω)).Monic := maximalIdealValuation_2.map _
  obtain ⟨A, B, hA, hB, hAB, hshapeImpl⟩ := submoduleIdentity_91 hSubmoduleEqValuationSubring hirr
  have hn : (W.map (spec σ ω)).natDegree = W.natDegree := maximalIdealValuation_2.natDegree_map _
  have hNatDegreeIdentity : ∀ i ≤ (W.map (spec σ ω)).natDegree,
      ((W.map (spec σ ω)).coeff i).totalDegree + (g + 1) * i ≤
      (g + 1) * (W.map (spec σ ω)).natDegree := by
    intro i hi
    rw [hn] at hi ⊢
    rw [Polynomial.coeff_map]
    rcases hi.lt_or_eq with hi | rfl
    · have h1 := (specLeTotalDegree ω (W.coeff i)).trans (hsizeInProof_2.2 i).1
      have h2 := Nat.mul_le_mul_left (g + 1) (Nat.succ_le_of_lt hi)
      nlinarith
    · rw [maximalIdealValuation_2.coeff_natDegree, map_one, MvPolynomial.totalDegree_one]
      omega
  have hAD := coeffLeNatDegree_2 (Nat.succ_pos g) hA hB hAB hNatDegreeIdentity
  have hBD := coeffLeNatDegree_2 (Nat.succ_pos g) hB hA (by rw [mul_comm, hAB]) hNatDegreeIdentity
  have hab : A.natDegree + B.natDegree = W.natDegree := by rw [← hn, ← hAB, hA.natDegree_mul hB]
  have hTotalDegreeLeG := hsizeInProof_2.1
  exact natDegreeNatDegreeMap hL hN hσ hNatDegreeLeG coeffInProof_58 maximalIdealValuation_2 hsizeInProof_2 hC hk hPolynomialEqZero_5 hA hB hAB hshapeImpl
    (fun j => (hAD j).trans (Nat.mul_le_mul_left _ (by omega)))
    (fun j => (hBD j).trans (Nat.mul_le_mul_left _ (by omega)))

end Arithmetic.EffectiveAlgebra
